# Twin A • discovery record (append only)

## 00 / Gate and immersion, 2026-12-12

**H.** Starting afresh: no pre-existing state in this workspace. Treat the immutable tar, the problem brief (including its six negative results), and independently derived mathematics as the inputs. The goal is a mechanism, not matching themes. No external literature, campaign material, Lean, or compiled environment used. Mathematical originality here means independent derivation, not a priority claim.

**S.** Direct binary gate: length 346624; SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`; 41 regular members. Reading the members in memory, never extracting.

**M.** No Goldbach, PrimeGaps or TwinPrimes filename; check bodies. The file list, not the gloss, will govern source mappings.

**R.** Find a common operation which implies a new constraint rather than storing the desired conclusion.

**P.** Sample disjoint definitions and index all final predicates, then set out the tournament.

## 01 / Raw immersion and tournament slates

**H.** Use the *actual* predicates rather than conventional short names. All line numbers are 1-based within `statements_only/<name>.lean` in the pinned tar.

**S.** `scripts/source.py` (default: hashes, count, theorem lines, keyword checks; optional `Name` or `Name:lo-hi` arguments) passed; 41 `statement` endpoints. Inspected in particular AbcInequalityRationals:15–18,28–30,40 (fixed tower!), AbcInequalityFields:45–47,57–58,68,76–85 and Relative:25–28,43–58 (discriminant and several different degree regimes), EffectiveSubspace:21–40,61–68 (small-height hyperplane, not just a finite union), EffectiveRoth:12–20, FourTermEquation:22–27 (7 yes, 8 excepted), ErdosSzemeredi:43–54 (asymmetric and many-fold), PolynomialValues:19–43, FueterPolyaExplicit:11–17, SkolemProblem:20–37,69–86,124–129,172–179, ArtinHolomorphy:27–51 (inertia fixed spaces and entire continuation), DedekindConjecture:10–22 (also compositum), ExtendedRiemannHypothesis:8–12, ClassGroupsAndFields:53–68, EffectiveMordell:35–52,101–107, VojtaConjecture:322–359, BogomolovMiyaokaYau:222–251,280–288,320–327, SzpiroConjectureSharp:172–201,242–247, LangSilvermanConjecture:352–377, SerreUniformityQuestion:67–109. The three prime-problem names also have no literal match in the bodies. No inference about compilation.

**M.** A root-discriminant loss is *allowed* on some geometric routes; work over a controlled point-dependent extension instead of a map from each whole curve. On the analytic side, nonnegativity for an actual constituent can be tested using cancellation between entire products, not merely the group cone. The literal rational abc threshold matters, as do the two different positivity tasks for recurrences.

**R.** Need a strictly positive budget after losses or strict analytic separation not inherited from the desired target.

**P.** Register five distinct candidates before selection. All comparisons are mathematical, not deadlines.

### 01A / Partial branch descent (Mordell, Vojta, ABC, fields)

**H.** Objects: covers with a base coordinate and a *subset* of fixed branch labels; arrows: base changes and maps of marked bases; operations: pullback of auxiliary Kummer torsors at points, subquotients and discriminant accounting. For `C_a` try the two square classes `x` and `(x-1)(x-2)(x-3)`. Their product is forced modulo squares by one moving factor. No height hypothesis.

**S.** Formal substitution `u²=x, v²=(x-1)(x-2)(x-3)` gives a fixed sextic `v²=(u²-1)(u²-2)(u²-3)`; degree at most four at a point. The genus-4 control projects by `x²-a` without any extension.

**M.** This is not a bounded Belyi map on `C_a`. Possible obstruction: discriminant cost of varying square classes or loss of too many labels. Survives: a fixed target without the moving point.

**R.** Control the normalized discriminant of the point lift solely by coefficient data. Then isolate the least fixed-curve inequality still needed.

**P.** Test V4 inertia and the cost per collision; look also for a small fixed rational abc certificate.

### 01B / Defect characters of local recurrences (Artin, Dedekind, Skolem)

**H.** Objects: a finite G-set or complex representation with its family of local inertia-fixed endomorphisms. Arrows: intertwiners and equivariant maps; operations: cycle decomposition, finite differences, Adams powers on unramified fibres, direct sum and exact sequence. Test the *difference of two actual permutation spectra* for Dedekind composita and monomial quotients at the quintic. No assertion of global positivity.

**S.** At an unramified prime, local traces are periodic integer recurrences for G-sets. The compositum expression looks virtual but sums of invariant subspaces have a literal intersection. Try to isolate a smaller effective complement than the regular action.

**M.** Local recurrence positivity cannot by itself be made a statement about critical-line divisors. Survives: actual representations and local Euler identities including inertia.

**R.** Identify the exact complements and ask what analytic estimate would suffice just for those, without assuming the full Artin statement.

**P.** Test using the two small nonnormal subfields and all possible tame local classes.

### 01C / Signed Euler shell transport (Artin, ERH, Dedekind)

**H.** Objects: Dirichlet series of prime-power traces with a marked Mellin translation parameter; arrows: linear character maps, induction and translation of the test; operations: compact log windows, convolution, subtraction of main/prime-square terms, powers of frequency shifts. A critical pole would force a coherent signed wave in smoothed prime data; test *upper* excursions without seeking two-sided Weil positivity.

**S.** The class function `g ↦ χ(g²)` has constant component equal to the Frobenius–Schur indicator. Thus the near-center bias reverses between orthogonal and quaternionic probes. Test both types, not a sign chosen after the fact.

**M.** A criterion exactly computing `ord` by a limit would just be an equivalent restatement. Need coarser arithmetic samples, a slack inequality or a strictly different sufficient estimate. Off-line contamination must be separated explicitly.

**R.** Design a one-sided test robust to sparse exceptional scales and quantify the price of missing scales.

**P.** Compute spin versus ordinary biases; examine sparse and aliased sampling.

### 01D / Integral tangent lattice (ABC, Szpiro, effective subspace)

**H.** Objects: coprime labelled multiplicative packets with one signed additive relation. Morphisms: relabellings and maps preserving both operations; operation: differentiate monomials in prime letters over the dual numbers, then impose the linearized sum. Test the first transverse (non-scaling) vector, not all successive minima.

**S.** With integer prime velocities `t_p`, `D(n)=Σ n e_p t_p/p`. The signed linear relation is one row. `W=aD(b)-bD(a)` is divisible by `abc/rad(abc)` using the three pair expressions. Its absolute upper bound involves only `ab` times logarithmic velocities.

**M.** Tiny internal kernel vectors may have W zero. Survives: transverse index; no presumption that a short representative exists or tracks the new quotient.

**R.** Compute exact image and smallest logarithmic lift; distinguish any new small-vector estimate from abc itself.

**P.** Test all four triples including the wild control.

### 01E / Overlap circuits (sum–product, four-term, Mordell)

**H.** Objects: finite labelled incidence complexes with *overlapping* additive and multiplicative checks, arrows: label-preserving embeddings, operations: gluing, transfer around a circuit and deletion of degenerate subcircuits. Rather than one joint fibre, impose additive/multiplicative equalities on alternating shared pairs. Forcing two consistent values of a starting vertex imposes projective holonomy identities.

**S.** Through a sum s then product p, the update is `t ↦ p/(s-t)`; its matrix is `[[0,p],[-1,s]]`. Three starts would force the product matrix scalar.

**M.** Many circuits might just retrace edges or admit free identities. Survives: concrete noncommuting operations on the same alphabet as the abc punctures.

**R.** Classify the first nondegenerate scalar circuits and the amount of independent additive/multiplicative structure they require.

**P.** Enumerate small lengths symbolically, and test actual labels from the triples.

## 02 / Tournament — elementary layers D and E

**H.** For each n in (a,b,c) put `x_n=rad(n)`, `h_n=gcd_{p|n}(v_p(n)x_n/p)` (empty gcd zero), `A_n=n h_n/x_n`; write the ordered triples as x,y,z; h,k,j; A,B,C. Prime support is disjoint, so integer prime velocities give *all* images `(A r,B s,C t)` independently. Impose `A r+B s=C t`. Let `R=xyz`.

**S.** The row `J=(A,B,-C)` and `W=(-bA,aB,0)` have 2-minors `cAB,-bAC,aBC` up to signs. Unimodular reduction of J to `(g,0,0)` shows `W(ker J)=(abc/R)K Z`, where

`g=gcd(A,B,C), K=gcd(z h k, y h j, x k j)/g`.

K really is integral: W is divisible separately by `a/x,b/y,c/z` from its three pair expressions. For a,b>1, `L=lcm(h/gcd(h,x),k/gcd(k,y),j/gcd(j,z))` and `g K L = h k j` (take reciprocals in the gcd formula; denominators in the reduced fractions `x/h,y/k,z/j` have lcm L and numerators have gcd 1 since x,y,z coprime). At the minimum positive W the log velocities are `(u,u+W/(ab),u+W/(ac))`. Common translations form exactly `L Z`: their common denominator divides x,y,z, so is 1. Center the extremes modulo L. For the smallest nonzero-W sup norm λ this proves

`c K/(2R) ≤ λ ≤ c K/(2R)+L/2`.

For `a=1<b`, u=0 and `λ=c K/R`. Swapping a,b covers the other orientation; 1+1=2 has no transverse direction. `scripts/packets.py`: exact Hermite determinants and constructive CRT lifts, 1297 further triples through c=92. For high / low / anti / wild respectively `(R,hkj as a tuple,K,L)` = `(53130,(2,1,1),1,2)`, `(53130,(6,6,2),6,6)`, `(2534,(1,2,15),1,30)`, `(210,(0,1,1),1,0)`. Corresponding witnesses `(-4996/11,47636/105,20869/46)`, `(-24/5,17/7,168/253)`, `(-38/7,1358/181,15/2)`, `(0,125/6,729/35)`. Factored the supplied m and new indices, did not recompute them from forms. In particular 15 in the anti log packet does not enforce even new index. Wild N=16R, not R.

**M.** First proposed translation period `lcm(h,k,j)` failed the extra check `3+4=7` (period 1, not 2); corrected by reducing fractions as above. Each h divides `∏ e_p` by comparing valuations at each prime (at primes outside x it divides each e; on x use the corresponding e). Thus K,L are `c^{o(1)}`: for sufficiently large primes `e≤2^e≤p^{ηe}` and finitely many small primes cost polylog. Consequently existence of log velocities of size `c^{o(1)}` uniformly is exactly *asymptotic* rational abc, not a mechanism proving it. No analogous implication for the individual modular degrees follows. Survives: exact index, including non-primitive prime exponents.

**R.** For a genuinely stronger test use bounded *individual* prime velocities `|t_p|≤C_η c^η` with W nonzero, not the norm of their three projections. Even this can be obstructed by large-prime CRT; test before promoting. To transfer to B2/B3 would need an integral relation with three disjoint multiplicative supports whose transverse image maps to actual Frobenius or wild lattice data; no such map assumed.

**P.** Do not select D as a proof of abc. Save the exact image and period.

### 02E / Projective circuit check

**H.** Alternate sum `s_i` and product `p_i ≠0` with one shared letter per step. Use projective matrix multiplication, allowing ∞ only in the ambient action, not in the incidence set.

**S.** `scripts/packets.py` expands `M(c,r)M(b,q)M(a,p)=[[-br,r(ab-p)],[q-bc,a(bc-q)-cp]]`. Three distinct finite starts fixed force a scalar (quadratic fixed-point polynomial). At length 1 scalar impossible, at length 2 exactly both sums zero and equal products. At length 3 exactly all sums nonzero, `p=ab,q=bc,r=ca`, giving `-abc I`. Tested on all four triples. Dividing successive starts by the corresponding sum turns every such word into three steps `u→1/(1-u)`. Length 4 with nonzero sums A,C,E,G and products B,D,F,H (respectively) yields `B/(AC)=F/(EG)=1-D/(CE)=1-H/(GA)` by the script's off-diagonal and diagonal equations, and conversely.

**M.** A scalar six-edge circuit may simply be the order-three permutation of the abc punctures, with a free starting point. The length-eight relations survive as a genuine complementary pair parameter, not a height bound.

**R.** Need a bound on *popular* such words: how many normalized complementary pairs can admit many starts inside the original finite set? For geometric transfer one needs a bound on points of bounded degree in intersections after excluding the above free actions. There is no canonical assignment from a single analytic field or wild model to a dense finite incidence set.

**P.** Keep as an explicit degeneracy filter. No inference against sum–product growth.

## 03 / Tournament — complementary representations and prime-square bias (B/C)

**H.** For H,K in a finite group G use the orthogonal complement of `C[G/H]+C[G/K]` in `C[G/(H∩K)]` via pullback. The intersection consists of functions constant on right cosets of `J=<H,K>`. This is an actual module; for irreducible V its multiplicity is `dim V^(H∩K)+dim V^J-dim V^H-dim V^K`. By exactness of inertia invariants in characteristic zero and the cycle Euler identity it realizes exactly the compositum factor in DedekindConjecture:15–20. The local power sequences satisfy `u_{n+ord(σ)}=u_n`, where σ is a Frobenius lift in the decomposition group. Their values can be negative.

**S.** `scripts/groups.py` computes P prime, h irreducible, 5 real roots, discr 1760557681, cycle types 5, 311, 221, 11111 at 2,3,17,101. Hence G=A5 (even, order divisible by 15, no order 15 subgroup by Sylow and no index 2 subgroup). f irreducible and **polynomial** discr `P^4·6151²`; checked sextic cycle compatibility for primes <250 excluding index primes. Subfield identification and lift as in brief, not proved by matching those cycles. Exhaustive multiplication in SL₂(F₅): 76 subgroups, 59 containing the centre, 1190 unordered incomparable generating pairs in the quotient, 1940 in the double cover. Script gives all fixed vectors and complement profiles using rational sums of conjugate characters. Quaternionic vs orthogonal: FS sums in doubled-pair notation `(2,1,1,-2,-1,-1)`. In particular the normalized prime-square bias in a wide log window at 0 has opposite signs for the two types (under prime equidistribution); it does NOT measure the sign of a global central order.

**M.** Trial basis `(3+3',3+3'+4,5)` and `(2+2'+6,4s+6,6)` is incomplete. Two distinct D10 give `(1,2,1)` in paired ordinary notation, two distinct C5 give `(1,4,3)` and in the odd lift also `(2,4,2)` in spin notation. Neither failure is evidence against holomorphy. Additional monomials: C5 gives `3+4+5` and `3'+4+5`; multiplication by centre-odd characters gives different spin tests. Survives: actual modules and a left inverse from a small Hecke library; negative coordinates require *collisions/multiplicities of entire factors*, not just cone feasibility.

**R.** Find a minimal arithmetic list of multiplicity events forced by defects, and a test from prime data that does not simply read the sign of a single Artin residue. For B1/B3 the same constructions apply to finite Galois quotients of division fields, not to an infinite image without a quantitative limiting theorem comparing the conductor/new congruence or integral differential lattices with the full sequence of finite layers.

**P.** Advance B+C as one survivor: first sharpen the arithmetic collision mechanism. In parallel carry forward A if the geometry stress check works.

## 04 / Tournament — point descent passes, with a smaller orbifold map

**H.** Anchor codes on P¹: columns in an elementary abelian 2-group, total zero; a row is an even divisor modulo 2 and specifies a quadratic function field extension. Morphisms are linear quotients on the code and projective changes of labels. The point fibre is a multiquadratic algebra. Fixed labels `0,1,2,3,∞`, variable sixth label a. Code with rows `(1,0,0,0,1;0),(0,1,1,1,1;0)`.

**S.** `scripts/anchors.py`: 60 full-support rank-two assignments on five fixed labels, 10 up to change of basis, each has nonzero column multiplicities 3,1,1. Point lift `u²=x, v²=∏_{i=1}³(x-i)` gives fixed genus 2 (sextic discr 6144). The supplied quintic family has polynomial discr `144·(a(a-1)(a-2)(a-3))²`, coefficients `1,-a-6,6a+11,-11a-6,6a,0` and the degree-ten family discr `2^26 a(a-1)(a+1)(a²+1)`. For the three local control polynomials the respective discr are `4,63741036105797148,-256`: polynomial invariants only. Exact cyclotomic collision norms for 1,2,3 are `p,2^p-1,(3^p-1)/2` (tested p=5,7,11,13,17). At odd good fixed primes, the parity vector of local projective intersections with the six branch sections has even weight for integral a, with at most one fixed hit. The code is nonzero exactly for an odd moving hit, independent of column choice. Hence the point extension has tame normalized discriminant cost exactly 1/2 per such prime. At 2 use the different bound for extensions of degree ≤4. No dependence on the height of the point in the upper bound.

**M.** A cubic map with completely split pattern `{-1,0,2,3,∞}` cannot accommodate the five anchors by a projective change (shape check). No marked double-critical square followed by a harmonic quotient worked in the specified finite search. First explicit map `s=(2x-3)², s(9-s)^8/8^8` works but degree 18. Unexpected rescue: the *four* labels `{0,1,9,∞}` in s map to `{-1,0,2,3}` by `z=3(s-1)/(s+3)`. Then `z²(3-z)/4=27(s-1)²/(s+3)³`, complement `s(s-9)²/(s+3)³`. Degree **6** in x, a translate of the inverse normalized Legendre j-map. The three unanchored points are 3/2 and the roots of `x²-3x+3`.

**R.** Quantify the direct degree-six implication, then look for a stronger *different* mechanism using only special Frey data, not full abc. Generalize the normalized collision budget and identify when partial descent is impossible. Neither normalized heights nor a finite monodromy code by themselves imply the B2 analytic statement; that would require zero control for the relevant zeta/Artin factors. No equality of polynomial discriminants with wild slopes.

**P.** Two survivors: A (fixed-anchor descent, Frey symmetry) and B+C (effective complement, spin and analytic collision removal). Next: exact characterize the latter, then exploit A deeply. D/E retained as diagnostics, not rejected by lack of generality.

## 05 / Zoom-out — two distinct places to buy slack

**H.** A: feed the new degree-six triple into a **second** Frey operation, and choose a 2-isogeny by the archimedean position of its cubic leg. B+C: let a library of induced entire factors obstruct actual divisor collisions. These routes do not infer control of one pillar merely from similarity to another.

**S.** A, homogeneous coordinates `(u,v)` for x, primitive rational, `H=log max(|u|,|v|)`: put `b=v(u-v)(u-2v), c=u(u-3v)(2u-3v), q=u²-3uv+3v²`; `U=27b², V=c², W=4q³=U+V`. Fixed factor log mass A is the sum over `v,u,u-v,u-2v,u-3v`; extra L,Q are logs for `2u-3v,q`. If T is the sum of log primes with odd fixed valuation outside 2,3, then `log N ≤ A/2+L+Q+T/2+O(1)`. Balanced extremal `A=5H,L=H,Q=2H` gives exponent 72/11 for the classical discriminant/conductor test. Using the unmodified Frey gives log Δ `4A+4L+6Q+O(1)`, and if one anchor shrinks, A can drop to 4H, leaving only `32-5s` at slope s near 6.5. **Instead quotient by (0,0)**: log Δ becomes `2A+2L+12Q+O(1)`. As q is real positive definite, Q stays `2H+O(1)`; the coefficients on A and L in Δ−sN are now negative at s>4. This saves *all* the balanced margin `36−11s/2` over Q, even for archimedean near collisions. Alternative radical-only margin `6−11s/2` for an abc exponent s. Need verify at the two small primes and in fields.

B, write orders of ordinary irreps as `A,B,C,D` for `3,3',4,5`, and spin `X,X',Y,Z` for `2,2',4s,6`. Nonnegative monomial coordinates include `U=A+B`, `V=U+C`, `D`, `F=A+C+D`, `F'=B+C+D`. If A=−k, then `B≥k, C+D≥k`, hence **F'≥2k**; similarly B. If C=−k then ζ and U vanish together to order ≥k. For spin use `F_s=X+Y+Z,F'_s=X'+Y+Z,G=Y+Z,H=Z`; also `J=X+X'+Z` via binary tetrahedral induction if its Artin factor is known entire. Spin complement profiles `(2,4,2)=2T_s,(2,2,2)=T_s+J` with `T_s=F_s+F'_s−Z`. Possible negative `Y=−1,Z=1,X=X'=0` is invisible to simple-zero bounds for all these factors. This is a formal integral vector, not a realized zero. Need avoid assuming the needed divisibility directly.

**M.** Real definiteness does not control small q at complex places. Isogeny weighting cannot be uniform under independently shrinking factors: convex combinations have total exponent 6, and making every loss harmless would require exponents ≤s/4,s/4,s/3, total ≤5s/6. On the analytic side F/F' simplicity is a strictly additional zero statistic, not given in the archive; central forced zeros make naive spin simplicity dubious. Neither calculation closes a main conjecture.

**R.** A: prove a subcritical discriminant estimate for just the isogenous packets; seek a transfer for arbitrary complex fields and a converse obstruction. B: reduce actual zero collisions to a coarser arithmetic moment statistic, preferably one insensitive to unknown ordinates.

**P.** Prioritize the real/Frey transfer first and check if the 72/11 threshold really survives normalization. Next: analytic second moments and stronger spin obstructions.

## 06 / Exact Frey packet and complex-place correction

**H.** Primitive rational `(u,v)`, nonzero sextic legs as in 05. Write `r=[3|u]`, `g=4·27^r`, `Q=q/3^r`. Then `(a,d,w)=(U,V,W)/g` is a coprime triple `a+d=Q³`, a square and three times a square in some order. The hidden source is `( (2u−3v+√−3·v)/2 )³=(c+3√−3·b)/2`. The outer Frey `y²=X(X−a)(X+d)` has `A=d−a,B=−ad`. Quotient `E*: y²=X(X²−2AX+(A²−4B))` via `(X+A+B/X,y(1−B/X²))` has kernel the chosen two points (degree 2 and O maps to O).

**S.** `scripts/frey.py` verifies the algebra and 15338 nondegenerate primitive samples, not the general proof. Outside 2,3 all homogeneous factors have disjoint zero loci (finite resultants 1,2,3 and leading coefficients supported there). At 2, q odd, b,c even; one has valuation 1 and the other ≥2 by `U+V=4q³` and odd squares mod 4 after division. At 3, if u is a unit, q is, U is divisible by 27, V a unit; otherwise v is a unit, q has valuation 1, b is a unit, c has valuation ≥4 from the three factors divided by 3. This proves the normalization. First proposed `8|ad` is false (`x=4`, valuation 2); the exact general guarantee is even positive valuation ≥2. At 3 the ad valuation is ≥3. Quotient invariants `c4*=16(a²−14ad+d²)`, `Δ*=−256adw⁴`. At primes >3 in its discriminant c4 is a unit; same at 3. At 2 its valuation is 4 so minimalization removes at most 12 from the discriminant valuation. No uniform semistability claim. In the four benchmark transports `x=1+a_input/c_input` the primitive gcd g, v2(ad), v3(ad), and odd-anchor product outside 2,3 are `(4,40,7,749155386262292527)`, `(4,14,9,31326064567)`, `(108,28,9,2474731)`, `(4,4,17,33499921)`. Input quality is NOT inherited by five-anchor parity. These are new triples and new curves, not recomputations of given m or r.

For rational or totally real x retain the quotient, using the unnormalized forms over fields. At any finite place scale `(u,v)` to min valuation 0 (degree six is even; the quotient coefficients scale by weights 6,12, so this gives an isomorphic model). At places over 2,3 minimalization loses `O(v(6))` uniformly by the fixed homogeneous c4 and Δ having no common zero, or by their integral Bézout identities on both charts. Elsewhere the model is minimal with tame exponent 0/1. Define A,L,Qlog by normalized finite orders of the five linear anchors, the extra linear, and q respectively in these local coordinates. Product formula gives `A≤5h+O(1), L≤h+O(1), Qlog≤2h+O(1)` and **equality to O(1)** in the last for totally real x by `max(u²,v²)/8≤q≤7 max(u²,v²)`. Write T for normalized log sum at odd fixed intersections outside 2,3. With `N=logTameCond`, `Δ=logMinDisc` in SzpiroConjecture:39–63, these imply

`Δ−s N ≥ (36−11s/2)h(x) − s T/2 − O_s(1)` for `4≤s<72/11` in the totally real case.

For arbitrary number fields replace Δ by `h(j(E*))`. The j-map has degree 36: numerator and denominator are homogeneous of degree 36 and coprime, including at ∞ (`scripts/frey.py` resultant before constants `2^232·3^216` and nonzero c4 at ∞). Thus `h(j*)=36h+O(1)` and the same inequality follows without reality. Likewise `h(U/W)=6h+O(1)` and its three-point radical is ≤ `11h/2+T/2+O(1)`. Consequently the *single fixed slope* `s=13/2` for these quotients with right side `s(N+d_K)+C` suffices for `h(x) ≤13 T+26 d_K+4C+O(1)` (`d_K=log rd K`). No use of slope 6+arbitrarily small ε. For `C_a` and integral a, `T≤rad_{>3}(a(a−1)(a−2)(a−3))≤4h(a)+O(1)` by the parity condition; nonintegral a additionally needs its denominator or homogeneous collisions. For translated Bolza degree ten, project to `t=x²-a` on the fixed `y²=t^5-t`; to use these particular five anchors there would need to be a projective identification; do not assume one. The fixed-curve route needs none.

**M.** Tried mixing three quotient weights `24/13,24/13,30/13` to get threshold 84/13 at complex places via at most one shrinking factor per embedding. **Invalid**: no bound of h on the *total* disjoint proximity over different embeddings. For the affine degree-7 product P of all finite labels, a root x of `M P(x)+1=0` with large integer M has `h(P(x))=log M`, `h(x)=(log M)/7+O(1)`. In locally primitive coordinates each finite factor has order zero outside 2,3: at integral x the product `−1/M` cannot have positive order, at nonintegral x leading terms dominate. This is the correct test of such uniform archimedean reasoning, not a counterexample on the family with small T and small root discriminant. Moreover, for odd M all p=2 coordinates with nonintegral x have homogenized P of order `7·(-v(x))`, so small-prime losses should not be assumed away without a bound. The j formulation bypasses this issue.

**R.** Prove the one-slope estimate just on this Eisenstein-cube 2-isogeny locus, possibly only with small T. With `s=13/2` the margin is exactly 1/4. The budget at `71/11` or `35/33` would be positive if supplied in the **right** height/field regime; no use of those negative-wall floors as theorems.

**P.** Shift to a harder structural question: is the degree-four point lift minimal among all fixed hyperbolic targets reached by an étale correspondence? A genus-2 trace argument looks decisive.

## 07 / Degree-four rigidity theorem — not just within Kummer codes

**H.** A *constant-target transport* is a connected correspondence `C ←^f Y →^g D` of smooth projective curves in characteristic zero, f finite étale of degree n, D fixed of genus ≥2, g nonconstant of degree k. Work over the geometric generic point of the moving `C=C_a`; equivalently make a finite cover of an open parameter curve to spread out a proposed correspondence. Claim: **n≥4. At n=4 the transport must be a normalized pullback of a V4 quotient of D branched over exactly the five fixed labels**, up to projective markings. This is not an obstruction to arbitrary non-étale, higher-dimensional or nonalgebraic transports.

**S. Proof.**

1. No map of Jacobians from C to a constant abelian variety is nonzero. Over the parameter line minus the fixed labels choose non-crossing arcs from a to four distinct finite fixed labels, meeting only at a, tangents cyclically ordered. The lifts in the branched double cover are simple closed curves. Orient their tangent lines at a on the same half-circle in the square-root chart; every pair intersects once with the same sign in the chosen order. Their alternating intersection matrix with upper triangle 1 has determinant 1, hence they span homology. Moving a once around the other endpoint along the arc gives the square of a Dehn twist on the lifted loop (the local double cover smooths a node with parameter a unit times the squared separation). On H₁ this adds ±2 times the intersection with the loop times its class. Any finite parameter cover retains a positive power of each loop; removing further exceptional points does not change this argument. A map to constant homology kills each image of `T^m−1`, hence is zero, and the complex torus map is determined by H₁. This holds after any finite extension of the function field. It also excludes embeddings into the Jacobian of any fixed étale cover of D.

2. Riemann–Hurwitz gives `g(Y)=n+1`, `k(g(D)−1)≤n`. Equality makes g étale, hence Y constant (finitely many degree-k topological covers, all constant after finite base change), impossible by `f*`. Degree k=1 is likewise impossible. For n≤4 this leaves only `(n,k,g(D))=(3,2,2),(4,3,2),(4,2,2)`.

3. The trace divisor `c ↦ g_* f^*(c)` on D has constant class in Pic by step 1. Its image in the complete system `|L|`, `deg L=n`, has no base point since g is finite. For a general point d of D the hyperplane of divisors through d pulls back to `f_* g^*(d)` of degree k (use the product of local equations along the étale branches). Thus the pullback of O(1) has degree k. On C genus 2, a line bundle of degree 2 or 3 has at most two sections (RR), so the trace spans exactly a pencil. Consequently f,g are the projections from the normalization of a fibre product of `C→P¹` of degree k and `D→P¹` of degree n. Indeed the incidence in the pencil gives the two maps and the generic divisor is reduced by separability, so all n sheets occur and the product is generically identified, not a multiple cover.

4. With `z^e=w^b` the normalized ramification over the C branch of index e is `b/gcd(b,e)` for b the D index. Thus every b divides **every** e over that value. At k prime a D branch forces total k-ramification in C and each b is 1 or k. For `(3,2)` at most 6 branch values give ≤6 defect in D, need 8. For `(4,3)` at most 4 give ≤8, need 10. For `(4,2)`, C uses its hyperelliptic pencil. D needs 10 transpositions on ≤6 labels, so **five doubles** or **four doubles and two singles**. `scripts/trace.py` verifies these budgets and the star matrix exactly.

5. Five doubles generate a transitive subgroup of the Klein four, necessarily V4. For fixed D there are only finitely many such quotients up to base automorphism since Aut D is finite. A constant projective five-subset among our six labels cannot contain a (take a cross ratio with three fixed labels). Thus only the five fixed anchors occur.

6. Four doubles plus two singles is impossible here. Modulo V4 the transpositions have the same image (branch product is 1); the group preserves a partition into pairs. The map factors `D→B→P¹` in two quadratic steps. The first involution is one of finitely many on D; B is fixed of genus 0 or 1 by RH. The upper cover is unramified over lower ramification (else index 4); each lower branch therefore gives a double. If B is rational it accounts for two doubles. Two *more* doubles pair up two disjoint pairs among the six fixed branch points on B of `D→B`. The involution on B exchanging both pairs is determined by three images, so the whole configuration is constant. If B is elliptic, its four lower branch values have constant cross ratio up to permutation: all involutions with rational quotient are `z↦t−z`, conjugate by translations. The four doubles must therefore be fixed labels. At least one single is fixed too. Normalize the lower target by the four fixed values; then the degree-two map is a fixed one precomposed with translation, up to finitely many choices. Prescribing the image of even one of the two fixed branch points of `D→B` permits only finitely many translations. Again the sixth label cannot move.

7. Conversely any full-support V4 code on the five fixed labels gives the asserted transport. Every quadratic character has even branch set missing a, so no common quadratic subfield with C; the product is connected. The local index criterion gives étaleness, also over a. The odd-cardinality full support forces column counts 3,1,1; there are ten choices of singleton pair. For a fixed D the exclusions also hold away from finitely many special a: bounded-degree correspondence existence is constructible over the 1-dimensional parameter (take tricanonical embeddings of Y of fixed genus and graphs of the two maps of bounded bidegrees, the open smooth, graph and étale conditions in the corresponding finite-type Hilbert schemes). An infinite exceptional set would include the geometric generic point. No uniform exception bound as D varies.

**M.** The trace argument rules out *every* degree ≤3 étale transport to a fixed hyperbolic curve, not just fixed Kummer subcovers. But it does not rule out a lower extension for the lift of some individual points. The degree-4 branched double-intermediate case would not be rigid for a general moving six-tuple with only four fixed labels; step 6 uses the fifth label substantively.

**R.** Can the optimal transport be made arithmetically special enough to prove the fixed-curve height estimate? In particular determine the precise Frobenius/differential structure of the choice with CM elliptic quotients.

**P.** Use the unexpected unique CM pair below to pin this to the local wild controls.

### 07b / Exact CM alignment

**H.** Choose singleton columns 0 and 3. The quadratic rows are now the functions `x(x−1)(x−2)` and `(x−3)(x−1)(x−2)`. Both elliptic quotients are **literally** `E₁: y²=t³−t`, under `t=x−1` and `t=x−2`.

**S.** `scripts/trace.py`: j-invariants by omitted label `0,1,2,3,∞` are `1728,21952/9,21952/9,1728,35152/9`. Two four-point characters omit the two singleton labels. Thus 0,3 is the unique simultaneous 1728 pair among the ten. Put `u²=x/(x−3)`; then `x=3u²/(u²−1)` and

`D: v²=3(u²−1)(2u²+1)(u²+2)`, `y₁=u v/(u²−1)²`, `y₂=v/(u²−1)²`.

The two pullbacks of `dt/(2y)` are `−3 du/v, −3u du/v`, verified symbolically. They span the regular differentials, so `Jac D` is isogenous to `E₁²` over Q. The moving lift is an **adjacency constraint** `t(P)−t(Q)=1` on two copies of precisely the dyadic benchmark curve, not a claim that its additive defect transfers unchanged through an even isogeny.

**M.** The earlier 0,∞ choice has a different advantage: `sqrt x` is unramified outside 2 for integral unit a on `C_a`, by the same parity test at 0 and ∞. Neither feature implies the other. The fixed CM alignment does not alone compare integral Hodge lattices at 2.

**R.** Bound the height of adjacent abscissae in the two prescribed quadratic characters with cost only the base and character discriminants; distinguish this from a general effective Mordell assumption.

**P.** Seek a genuine gain from the full set of ten codes rather than another change of coordinates.

## 08 / Wild breakthrough in the transport mechanism: Swan = fractional second-Hodge loss

**H.** A different use of the same principle: *measure descent before rounding to the base lattice*. For each k≥1 set `m=2k`, `C_k: y²=(1+x²)(x³+3^{2m} x+3^{3m−1})`; k=1 is the ternary control. Normalize v(3)=1. Fix a root `r=3^m t`, `t³+t+1/3=0`; the three roots have valuation −1/3 in t, and pairwise t-distances of valuation zero. `π=1/t` is a uniformizer with Eisenstein equation `π³+3π²+3=0`, discriminant `−7·3⁴`. For every finite `F/Q₃`, ramification index e, let V be the two-dimensional trace-free complex permutation representation of these roots on restriction to F. Define

`d_F=max_{s∈F} min(m,v(r−s)),  w_F=m−d_F`.

The maximum exists by discreteness in a finite extension. This is a *metric* quantity, defined without conductors. We derive it independently from the stable section norm and from the finite Artin action.

**S1. Stable charts and lattices.** In the inner disk `x=r+3^m X`, divide the cubic by `3^{3m}` to get `X³+3tX²+(1+3t²)X`, reduction `X³+X` since `v(t)=−1/3`. It is separable mod 3, proving also the root distances via Hensel. The other factor reduces to 1. The outer component after normalization `Y=y/x` also gives `Y²=x³+x`. Both are forms of the good reduction of the dyadic-control curve E₁ at 3 (scale by a fourth root of −1 over F₉). The two Gauss extensions have distinct genus-one residue fields in the sense of distinct valuations, not distinct isomorphism classes. They must occur as components on a semistable model after extension: a positive-genus divisorial valuation cannot be exceptional over a smooth surface point or a resolved node (those blowups add only rational components). The genus formula and stability now leave just these two elliptic components in a tree with one edge. Equivalently the separating annulus in x has length m and its quadratic preimage length m/2 by the odd cluster size: for `0<v(x−r)<m` the two factors are a unit square and `(x−r)³` times a unit square on the open annulus (2 invertible). Thus normalized stable node thickness k. The norm calculation itself needs only the two components, not this last length identification.

Put `η=dx/(2y), α=3^k η, β=xη, γ=(x−r)η=β−hα`, `h=r/3^k`. In the outer component the orders of `(α,γ)` are `(k,0)`, in the inner `(0,k)`. After removing orders their ratios have nonconstant residues (coordinates x and X up to inversion); hence no cancellation of distinct monomials of the same degree at either Gauss place. Membership in the stable relative dualizing lattice of a generically regular form is exactly nonnegative order on both components by normality and invertibility (horizontal orders are already nonnegative). Thus, over any sufficiently large stable field with ring O,

`L₁=Oα+Oγ=Oα+Oβ`, `L₂=Oα²+O·αγ/3^k+Oγ²`.

Here degree two is exhaustive by RR and linear independence of `1,x,x²`. Multiplication `Sym² L₁→L₂` has normalized determinant length k. The generic vector `ω_k=α+β` has order 0 on both components. For β the inner order over the base is `k−1/3`; the best correction by `cα` for `c∈F` gives inner order `k−w_F`. In fact `ord_inner(β−cα)=min(k,v(h−c))`. The uncorrected rational-center disk `v(x)=m−1/3` gives ω_k the Gauss differential weight `k+(m−1/3)−3(m−1/3)/2=1/6`, while the best F-center stopping at depth d_F gives `w_F/2`. Precisely this weight is defined by `v(dx)=depth, v(y)=v(cubic)/2` at the indicated generic disk; it is not an assertion about every possible definition of log cost. On those disks `v(x+3^k)=k` generically since `d_F≥m−1/3>k`. This independently reproduces both numerical slopes in the question at k=1.

**S2. Rounding theorem.** Intersect the stable lattices with F-rational spaces of forms; write R for the valuation ring of F. Degree one gives `Rα+Rβ`. For `aα²+bαβ+cβ²` the three tests in L₂ are `c∈R, v(b+2ch)≥−k, v(a+bh+ch²)≥0`. Since h integral, these reduce to `c∈R, v(b)≥−k, v(a+bh)≥0`. The possible b form exactly the fractional ideal cut out by `v(b)≥−k+w_F` (approximate h by `−a/b`); for b=0 the kernel is integral a,c. Projecting to b proves

`length_R((L₂∩F-forms)/Sym²(L₁∩F-forms)) = e k − ceil(e w_F)`.

Thus even though L₁ descends exactly, the loss at L₂ is not determined by just the two stable component types or L₁. At k=1 over Q₃ multiplication on the two **intersections is an isomorphism**, even though the stable determinant has normalized length **one**. The split control with cubic `x³+3^{2m}x`, r=0, has the same component and thickness calculation but zero loss. We are computing intersections of stable lattices, not equating them with an arbitrary unstable model's pluriform lattice.

**S3. Artin calculation.** The splitting field is unramified or cyclic cubic over an unramified extension of F: the quadratic discriminant field comes from the unit −7, and the even permutations form C₃. If inertia acts nontrivially, `v(σt−t)=0` for a generator σ. Consequently no F-approximation to t can have error of valuation ≥0: an integral difference would have inertia-invariant residue. If inertia is trivial, t lies in an unramified extension. Its class modulo integral elements is Galois invariant since all root differences are integral. It descends to F by removing its finitely many negative uniformizer digits in turn (residues are fixed). The same digit argument for approximation to any negative threshold shows that unramified extensions cannot improve a positive w: all conjugates of t differ integrally, so any closer unramified approximant has its digits below that threshold fixed. In particular work after the unramified quadratic step without changing w or the normalized inertia filtration.

In the ramified case take the resulting totally ramified cyclic extension E of degree 3, best `s₀` for t and `L=−v_E(t−s₀)=3e w_F`, with v_E integral. Then `3∤L`: otherwise the leading residue could be removed in the base since the residue fields agree. Choose `j=1 or 2` and an integer l with `−jL+3l=1`. A uniformizer is `z=(t−s₀)^j ϖ_F^l` with ϖ_F a uniformizer of the unramified base step. Since `σt−t` is a unit, `v_E(σz/z−1)=L` by expansion (j prime to 3), so the sole lower jump is L. V has no inertia invariants then, and its Swan conductor is `2L`. Both sides vanish in the unramified case. Thus **for every F**

`6 e w_F = Swan_F(V)`, 
`inner correction loss = Swan_F(V)/(6e)`, `center weight = Swan_F(V)/(12e)`,
`integer second-Hodge deficit = ceil(Swan_F(V)/6)`.

The right hand side was not used to define the left. This is a local exact link between a finite Artin action and a stable pluriform descent problem. It does not supply the missing global sign of any Artin order. At the original base, `w=1/3`, `L=1`, `Swan=2`, and the weight is `1/6`. Reduction of the inner chart under wild inertia is translation by a nonzero root of `T³+T`, preserving its differential yet acting nontrivially on the curve. `scripts/wild.py`: k=1 polynomial and uniformizer discriminants `−3720087,−567`, inner/outer equations, residue translation, multiplication matrix determinant 3, exact fractions and sign-code counts. A previous first attempt at `trace.py` used Python int on a symbolic comparison; fixed by comparing concrete indices.

**M.** A conductor blind spot appears if one rounds or takes invariants at degree one first. The *fractional* loss, not its ceiling, remembers the jump after tame base change. The analysis uses odd residue characteristic and one cubic cluster; the 2-adic controls do not satisfy this hypothesis.

**R.** Does the same computation factor into a sum of conductor-weighted centre losses for several disjoint wild tails, or acquire extra joint approximation terms? At 2 replace the tame annular square-root calculation by separable residual covers; no extrapolation `Swan/12` to Q₈.

**P.** Pursue the multi-centre obstruction only if it sharpens this calculation; carry the actual induced-character viewpoint to the non-solvable benchmark.

### 08b / The common five-character cover

**H.** On the five fixed labels take all even parity rows. This is a degree-16 elementary abelian cover H of P¹ and pulls back étale to `C_a` by the index argument. The five weight-four characters omit one label each, the ten pair products have weight two.

**S.** RH gives `2g(H)−2=16(−2+5/2)=8`. The five four-point quadratic quotients account for all five differentials by their distinct characters, so `Jac H` is isogenous to the product of the five elliptic quotients. At a tame odd hit of one fixed label, exactly four of the five elliptic characters and four of the ten two-point characters ramify (`wild.py`), and **all ten** optimal genus-2 covers do. Equivalently the normalized local discriminant is 1/2 in each nontrivial multiquadratic lift; it does not improve by choosing the best pair after seeing the prime.

**M.** The entire family cannot be optimized by choosing different singleton pairs locally. Pair selection changes the fixed Jacobian, not this tame cost. The product of all five weight-four square classes is trivial; the quadratic field letters are not independent.

**R.** Need a global effect from simultaneous elliptic points on the five twists rather than a smaller local discriminant.

**P.** Retain as a rigidity/cost control. No slope transferred at 2 by an inseparable mod-2 isogeny argument.

## 09 / Non-solvable library — one bottleneck for both ordinary Dedekind assertions

**H.** Use the finite image in the brief; work over Q with the usual Artin formalism (induction of Euler factors, meromorphic continuation and functional equation by Brauer induction, and entire nontrivial finite-order Hecke L-functions as background theorems). No invocation of Artin holomorphy for general irreducibles. Notation of 05: A,B,C,D for 3,3′,4,5 and X,X′,Y,Z for 2,2′,4s,6; letters stand for characters or corresponding local orders as specified. Products of Ls correspond to sums. 

**S.** `scripts/chars.py` independently computes the nine classes of SL₂(F₅), the character table (from a faithful SU₂ character t and its Galois conjugate t′: `1,t²−1,t′²−1,tt′,t⁴−3t²+1,t,t′,t³−2t,t⁵−4t³+3t`), column orthogonality and all subgroup dimensions. These are actual characters by symmetric powers and tensor products; the faithful character is the binary icosahedral realization in the brief. Its order-10 trace is fixed up to interchanging the two classes by choosing a primitive eigenvalue, and powering gives the other traces. Character degrees square-sum to 120. First script pass accidentally reused a class representative variable as a subgroup dimension; corrected, all 76 profiles pass. Frobenius reciprocity using the listed real parts of linear characters suffices since all target characters are real:

- On normalizers of C10 and C6 (binary dihedrals), the two sign characters of the cyclic-index-2 presentations give `U=A+B`, `V=A+B+C` on induction. Central-odd linear characters (rotation generator −1, other generator i, real part zero off the cyclic subgroup) give Z and `G=Y+Z` respectively.
- Cyclic C10 weights 1,2,3,4 give `X+Y+Z`, `A+C+D`, `X′+Y+Z`, `B+C+D`. The weight-2 and -4 factors therefore descend from the cyclic C5 in the quotient.
- A nontrivial cubic character of binary tetrahedral modulo Q₈ induces D. The natural degree-2 restriction there induces `J=X+X′+Z`. **J is not being treated as a monomial by this argument.** None of the results below need it entire.
- `1+C` is the permutation character of h. `1+D` and `1+D+U` are those of the supplied F₆ and F₁₂. Thus U really is the quadratic Hecke factor for `F₁₂/F₆`: by no C₃ inertia in D10 and total reality, this quadratic extension is unramified also at infinity. Its conductor as a Q-series is `P⁴`, not 1.

At every point in the open strip use integer orders. For ordinary C one has

`−C ≤ min(ord ζ, ord U)` when C is negative,

because `ζ·L_C` and `L_U·L_C=L_V` are entire there. For A=−k<0, U forces `B≥k`, and `A+C+D≥0` forces `C+D≥k`; hence `B+C+D≥2k`, and similarly exchanging primes on characters. These are global *coincidence and multiple-zero costs*, not exclusions based on formal feasibility alone.

For any H,K in A5, the multiplicities of A and B are equal in each permutation representation (Galois conjugate characters), hence in every quotient or complement in 03. Since U and D are entire, **entireness of C suffices for every nested quotient and every compositum of subfields of this A5 extension**, and is necessary as the quintic quotient by Q. This covers all relative bases among those subfields because the permutation differences are taken after induction to Q. For the binary extension the same sufficient list is C, `X+X′`, Y; Z is already monomial. No classification of proper subgroup automorphy is needed. In the fundamental strip nonnegative orders suffice; outside it use the completed functional equations, nonvanishing to the right, and at 1 nonvanishing of nontrivial Artin factors by Brauer and the simple-pole theorem for the inducing trivial characters (total coefficient of trivial inductions = inner product with 1). Gamma factors introduce no finite poles of the ordinary L on dividing the completion away from its poles.

**M.** The smaller dihedral basis retained in 03 cannot span all such complements positively. In particular negative Y with `X=X′=0,Y=−1,Z=1` survives these selected monomial tests even if J is nonnegative. Neither irreducibility of h nor knowing its finite factorizations excludes an analytic coincidence.

**R.** Test **only ζ against U** in prime data for both ordinary Dedekind assertions. For full Artin also need a sign-sensitive mechanism beyond disjointness; try an integer excess energy with a spectral gap.

**P.** Advance to sparse spectral transport, using only unramified prime counts, no unknown zero ordinates as test parameters.

## 10 / Sparse arithmetic energy: a gap without a test at an unknown zero

**H.** For the benchmark group take a real nontrivial irreducible χ or a positive sum of them. The argument uses the standard completed meromorphic Artin functional equation, the Hecke explicit formula via Brauer induction, ordinary Chebotarev prime asymptotics and the classical van der Corput second derivative bound. These are mathematical inputs, not checks of analytic continuations in Python. Write ε=0 or 1 for a pure archimedean parity, d for dimension, Q for Artin conductor and `ν=|G|^{-1}Σ_g χ(g²)`. For mixed sums add the separate gamma factors. Let `B_h` be fourfold convolution of uniform probability density on `[−h/2,h/2]`; `b_h(t)=sinc(ht/2)^4` for Fourier transform with kernel `exp(−itx)`. Use the real prime-only signal

`S_{χ,h}(y)=Σ_{p unram} χ(Frob_p) log(p) p^{−1/2} B_h(log p−y) + ν/2`.

For the trivial character also subtract `e^{y/2} ∫ e^{t/2} B_h(t) dt`. Direct sums and character projections are the morphisms; operations are smoothing, translating, nonlinearly spaced sampling and taking a second tensor moment. No target zero is an input.

**S1. Coarse gate.** For one fixed width h₀>0, subexponential growth of `∫₀^Y |S_{χ,h₀}|²` (bound by `O_δ(e^{δY})` for every δ>0) rules out *all* off-line nontrivial divisors of Lχ. Indeed the sum including all powers and ramified factors, without the added ν/2 but with pole subtraction if needed, differs by o(1) as y→∞. k≥3 powers cost `O_h(poly(y)e^{−y/6})`; ramified primes cost exponentially little. Prime squares give ν/2 by weighted partial summation from Chebotarev (`du/u=dt/2` for `t=2log u−y`). Laplace transform on y≥0 converges locally uniformly on `Re s>1/2` with weight `exp(−(s−1/2)y)` by Cauchy–Schwarz. In `Re s>1` it is `−(Lχ′/Lχ)(s) b_{h₀}(i(s−1/2))` plus an entire lower-end correction and the explicit subtraction for the pole at 1. The multiplier has no zero off the critical line. Meromorphic uniqueness and reflection prove the assertion. This is an ERH-strength gate, **not a way of getting ERH for free**. It can be replaced for a family by ERH of the full normal field, since every monomial L is an abelian factor of its zeta, and the latter factors have no poles in the strip.

**S2. Critical gap.** Under this gate (or the corresponding line-support conclusion), for each fixed h,

`S_{χ,h}(y)=−Σ_γ m_χ(γ) b_h(γ) exp(iγy)+o(1)`

where integer m are *net* orders at `1/2+iγ`. This is the translated explicit formula: the positive prime side uses the shifted B-spline and the reflected prime side is absent for y>2h; the gamma integral tends to zero by integrability and Riemann–Lebesgue, and the reflected trivial pole contributes `O_h(e^{-y/2})`. Brauer plus Hecke zero counting gives absolute summability (`O(T log(2T))` absolute divisor mass, weight `O_h((1+|γ|)^{-4})`). B-splines may be approximated by smooth compact tests with the same integrable Fourier majorant. The samples **`y_n=n^{3/2}`** have zero asymptotic density on the log scale yet do not alias distinct frequencies: for fixed nonzero difference λ the second derivative on dyadic blocks is comparable to `|λ| n^{−1/2}` so the normalized exponential sum tends to zero. Absolute convergence allows finite truncation before averaging. Thus

`M_χ(h)=lim_N N^{-1}Σ_{n≤N} |S_{χ,h}(n^{3/2})|² = Σ m_χ(γ)² b_h(γ)²`.

For `4h<log 2` the *unshifted* explicit formula with test `B_h*B_h` has no prime terms. With `Γ_R(s)=π^{−s/2} Γ(s/2)` put

`B_χ(h)=(1/(2π))∫_R b_h(t)² [log Q+2d Re (Γ_R′/Γ_R)(1/2+ε+it)]dt + 2·[χ trivial]·b_h(i/2)²`.

For a sum use the multiplicity of the trivial constituent. Then `B_χ(h)=Σ m_χ(γ)b_h(γ)²`. Therefore

`M_χ−B_χ = Σ m_χ(γ)(m_χ(γ)−1)b_h(γ)² ≥0`.

Each pole of depth k costs `k(k+1)` in the h→0 limit, as does a zero of multiplicity k+1. **A single aggregated strict liminf <2 for any fixed finite list of these channels excludes all their poles**, by Fatou, with no quantification over zero locations. Equivalently it enforces simple nontrivial zeros as well. Signed m cannot cancel against other ordinates or other channels in that statistic; coincident zeros in *different* channels are allowed. No exchange of the order of the two limits is permitted. Coarse gate plus the bound for `A,B,C,X,X′,Y` suffices for Artin over the binary benchmark (D,Z already Hecke). Adding the coarse gate for D,Z and ζ covers ERH of the normal field. Using all nontrivial channels gives algebraic class measurements: `Σχ(g)=#{a:a²=zg}` including trivial, by Frobenius–Schur and the central sign z=−I, verified class by class in `chars.py`. Inertia C₃ gives conductor powers `(0,2,2,2,4;2,2,2,4)` at P, so full nontrivial baseline has finite term `20 log P` and arch dimensions 15 even +14 odd under the supplied minimal lift. Cost and root number of the lift were not computed independently. `shells.py` verifies four-box mass 1 and squared norm 151/315 at unit width, and the finite multiplicity identities. No asymptotic bound was tested numerically.

**S3. Weaker, specific cross test.** For ordinary Dedekind alone one can use *two already entire-in-the-strip* channels ζ and U. Prime weights of U need only the number r of roots of h mod p:

`χ_U=(2−13r+8r²−r³)/2` for `r=5,1,2,0`, values `6,−2,0,1` and ν=2. C has trace r−1. Under the coarse gate for ζ,U only, the mixed mean is `Σ m_ζ m_U b_h²` by the same sampling. Terms are nonnegative. ζ has no central zero by the alternating eta series, so every coincidence costs at least 2 including its reflection; `liminf_{h→0} mixed <2` rules out C poles and suffices for all ordinary Dedekind quotients/composita without a simplicity condition. `shells.py`: `(p,r,U,C)=(2,0,1,−1),(3,2,0,1),(17,1,−2,0),(101,5,6,4)`, 16246 formal tuples pass the hypotheses in the sampled cube and the collision-cost implications hold throughout. Actual arithmetic orders remain unknown.

**M.** This is not a proof from square-positivity: the second moment is automatically nonnegative, while the required **upper** excess estimate is entirely new input. The full criterion is a simplicity-strength reformulation, not a stand-alone foundational advance. Cross testing avoids simplicity but still asks for ERH on two channels and disjointness. Linear sample spacing can alias frequencies; replacing it by `n^{3/2}` matters. Spin forced central vanishing is not a pole and a simple forced zero costs zero.

**R.** Eliminate the line-support gate for the ordinary Dedekind cross test; seek a subfactorial upper bound for a finite arithmetic matrix that is independent of any positive strip assertion.

**P.** Switch from sampled phases to scaled Bézout jets. Keep sparse gap as a quantitative diagnostic, not as an answer to the positivity wall.

## 11 / Removing the line gate: arithmetic Bézout jets of polynomial data length

**H.** Object: a row `(f,g)` of entire functions of order at most one with `f(0)≠0`, target h entire of order at most one. Operations: translate the centre, differentiate, convolve Taylor coefficients and take the least-norm lift of h in the length-n jet algebra `C[z]/zⁿ`. Changes of generators by invertible entire matrices preserve local ideals (not finite norms). Let `R=ceil(sqrt n)`, `T_n(f)` lower triangular convolution by the first n coefficients of `f(Rz)`; put `M=[T_n(f) T_n(g)]`, `b=T_n(h)e₀`,

`β_n²=b* (M M*)^{-1} b = det(M M*+bb*)/det(M M*)−1`.

This is a finite matrix defined even when a pole conjecture is false. It contains neither a strip parameter nor a list of candidate zeros.

**S1. Exact radius law.** Let ρ be the distance to the first point where `ord h < min(ord f,ord g)` (∞ if none). Then

`lim β_n^{1/n}/R = 1/ρ`.

For r<ρ solve `f a+g b₁=h` analytically on a neighborhood of the closed r-disk: interpolate b₁ at each of the finitely many f-zeros to make `h−g b₁` divisible by f there. If g vanishes to at least the f-order there is no constraint; otherwise prescribe the jet of h/g after cancelling its removable zeros, to the order difference. Then divide to get a. Cauchy on radius r gives `β_n≤C_r sqrt(2n) max(1,(R/r)^{n−1})`. In the other direction, take a failing point w, order j of h there. For the minimizing degree <n polynomials a,b₁, the residual `E(z)=h(Rz)−f(Rz)a(z)−g(Rz)b₁(z)` vanishes to order n at 0 and has j-th derivative `R^j h^(j)(w)≠0` at `w/R`. Its unit-disk sup is at most `exp(o(n))(1+sqrt(n)β_n)` by order one and the choice of R. Cauchy's coefficient estimate and the geometric derivative tail for `|w|/R<1/2` bound that same derivative by this sup times `O_j(n^j)(|w|/R)^{n−j}`. Taking nth roots proves the lower bound. The argument also works for a single column block and for finitely many generators with the local ideal condition. In particular the threshold is a **half n log n barrier** in log β: a fixed positive saving on any subsequence suffices, even without uniform estimates on all n.

**S2. Stability.** Absolute entry errors ≤`n^{-4n}` in the scaled matrices and target do not affect the law. The triangular f block has inverse from 1/f on a fixed small disk, of norm at most `n^{(1/2+o(1))n}`; same up to factor 2 after perturbation by Neumann. Target norms are `exp(o(n))`, so minimizing solutions have norm ≤`n^{(1/2+o(1))n}`. Correct an old solution with the perturbed right inverse, or conversely: the change in β is `≤ n^{(−3+o(1))n}`. The matrices can therefore be rounded to rationals. The resulting distance statement also covers β=0 and ρ infinite.

**S3. Polynomial coefficient horizon.** For the **ordinary quintic test**, take s=2+z, `f=s(s−1)Λ_ζ(s)`, `g=Λ_U(s)`, `h=1` with completed functions. Both entire of order one; U is the unramified quadratic Hecke factor in 09, root sign + by the ratio of completed Dedekind zetas. Here and below use standard Hecke continuation, completed FE, vertical decay and Mellin inversion, not ERH. For any ordinary channel used here with degree d, conductor Q, all-even archimedean factors and sign w, write `Λ=Q^{s/2}Γ_R(s)^d L(s)`. Put `W_d` equal to the multiplicative convolution of d copies of `2 exp(−π x²)` with measure dx/x. Its Mellin transform is `Γ_R(s)^d`. Then with `Θ(y)=Σ_{m≥1}a_m W_d(my/√Q)` one has

`Λ(s)=∫₁^∞ Θ(y)(y^s+w y^{1−s})dy/y + [ζ]·(1/(s−1)−1/s)`.

This follows by shifting the inverse Mellin contour and substituting `y↔1/y` in the lower half, with residues at 1 and 0 for ζ. For z≥1, `W_d(z)≤C_d exp(−c_d z^{2/d})`: split the product of Gaussians in half and use AM–GM on one half; distribute `z=∏ x_i` across the other, bound the last `x_d exp(−π x_d²/2)` by its sup and integrate the rest. Local unitary determinants give `|a_m|≤d_d(m)≤m^d` (d-fold divisor count). On `|s−2|≤2`, truncating at

`X_n=ceil(√Q · n^{d/2+1})`

leaves error `O_{d,Q}(exp(−c' n^{1+2/d}))`, by integrating the tail with fixed polynomial losses. Cauchy, one derivative if needed, multiplication by `s(s−1)` for ζ, and R-scaling still give entry errors `o(n^{-4n})`. Integrals may be enclosed to this precision: e.g. split off the explicit Gaussian tails, use compact logarithmic coordinates for the convolution (an escaping negative coordinate forces a positive one since product ≥a fixed positive lower bound), then interval Taylor integration. Only the *number of Euler coefficients needed* is claimed polynomial, not the cost of obtaining or integrating them, or a practical range for the given P.

For ζ take d=1,Q=1. For U take d=6,Q=P⁴, hence **`X_n=P² n⁴`**. The coefficients require only the factorization degrees of h at p≤X_n: for powers use the root count `r_k=Σ_{l|k} l·(# factors of degree l)` and the cubic trace polynomial of 10. At P inertia C₃ is centralized by Frobenius as `P≡1 mod 3`, and its centralizer in A5 is C₃, so the trace on U-invariants is 2 at all powers. Reconstruct local coefficients by `k a_{p^k}=Σ_{j=1}^k χ_j a_{p^{k−j}}`; extend multiplicatively. No basis of F₁₂ or lift computation is needed for this *Dedekind* test. `scripts/jets.py` computes a_U through 128 and checks exact rational Gram determinant identities. For `f=1−z/2,g=2f,h=1`, `β_n²=(1/5)Σ_{j<n}(R/2)^{2j}`; at n=16 it is 286331153, versus 1/2 for the disjoint pair `1∓z/2`. A second model with a double common zero checks the target-order distinction. These are checks of the mechanism, not simulations of analytic outcomes.

**S4. Consequences and beyond simplicity.** If `β_n≤n^{(1/2−δ)n}` for some fixed δ>0 and unbounded n on the above prime-generated array, then ζ and U have no common nontrivial zero, hence **both Dedekind assertions inside the ordinary splitting field** by 09. This is not equivalent to Dedekind: common zeros could be harmless. No line gate. Moreover if a C pole exists at s₀ then `lim β_n^{1/n}/R ≥ 1/|s₀−2|`.

To cover A,B as well, let `u=Λ_{A+C+D}(s)` and `v=Λ_{B+C+D}(s)` (different letters from script coordinates), both monomial entire factors. Use the two additional jet targets `(u,∂u; v)` and `(v,∂v; u)`. No local ideal failure says `|ord u−ord v|≤1`. This allows *unlimited shared multiplicity*, unlike simplicity of either factor. As the difference equals A−B in the open strip and `A+B≥0`, the integer orders A,B must be nonnegative. Thus the three jet savings suffice for ordinary Artin, independently of ERH. Degree 12, Q=P⁸ for each, giving coefficient horizon `P⁴ n⁷`; these latter two channels need oriented five-cycle classes, not just the factorization degrees. The Hecke inductions are nontrivial order-five characters of the everywhere-unramified C5 extension over F₁₂ (no inertia intersects C5), self-dual upon induction. In the standard unramified Hecke functional equation the sign is the character evaluated on a different ideal or its inverse, a fifth root of unity; real self-duality therefore gives +1. Alternatively the full theta sign can be retained as FE data. No assertion of a spin reduction by the same three tests.

**M.** The exact radius *criterion* alone is an ideal-membership restatement. The extra deliverables are a quantitative exponential obstruction, robustness to rounding, polynomial coefficient length, and the choice of different, stronger local conditions (one collision ban, two derivative imbalances) which imply two archive pillars without assuming any sign or line assertion. A pole is not necessary for the radius to be finite. There is no proof of the half-log saving yet. The prime requirement `P² n⁴` is large even for very small n; tiny toy matrices are not arithmetic evidence at that horizon.

**R.** Obtain `log β_n ≤ (1/2−δ)n log n` along an unbounded subsequence in the first array alone. For instance estimate the Gram determinant ratio using arithmetic Toeplitz structure; avoid replacing it by an assumption on distances between completed zeros. The two oriented imbalances are independent additional targets for full ordinary Artin.

**P.** Try to get a determinant estimate or a sharp bound on its possible obstructions; consider whether fixed sampled shift operators can bypass common central zeros. Then audit.

## 12 / Five directed defects lift the jet mechanism to 2.A5

**H.** Continue 11, with **only monomial** completed functions `u=Λ_{X+Y+Z}, v=Λ_{X′+Y+Z}, g=Λ_{Y+Z}, h=Λ_Z` evaluated at `2+z`. For a directed pair `p→q` use jet data `(p,∂p;q)`. Local success means `ord p−ord q≤1`, not that p divides q. Consider the five pairs

`u→v, v→u, h²u→gv, h²v→gu, g³→huv`.

**S.** In orders, success is precisely

`|X−X′|≤1,   Z−Y+|X−X′|≤1,   Y−X−X′≤1`.

If Y<0 then `Y+Z≥0` forces `Z−Y≥2`. If X<0, then X′≤0. The last inequality gives Y≤0, so Y=0. Now `X+X′≥−1` forces `(X,X′)=(−1,0)`; the middle inequality gives Z≤0, contrary to `X+Y+Z≥0`. Interchange X and X′. Z is already entire. Thus **five jet savings and the three ordinary ones suffice for the full binary benchmark Artin statement over Q**, with no ERH assumption. The same would imply all nonnormal Dedekind tests inside that extension by 03. This is a reduction to stronger distributional input, not a proof of it.

The completed spin factors have `(d,log_P Q)=(12,8),(12,8),(10,6),(6,4)` and odd gamma parity. In 11 replace the elementary Gaussian by `2x exp(−πx²)`. Signs may be supplied as FE data, or determined once by comparing the two candidate theta completions with absolutely convergent Euler values at rational real s>1: the difference is twice the second theta integral, not identically zero by uniqueness of Mellin transform on the half-line and nonzero L. The latter nonvanishing of the positive-half theta follows also from the first coefficient dominating for sufficiently large y (or real analyticity and Mellin uniqueness). Dovetail rigorous rational enclosures until one sign is separated. This is a finite preprocessing argument, not a computed sign table. Truncate **before** taking finite products and derivatives; 11's estimates on a fixed disk give the same `P⁴ n⁷` maximum horizon for fixed FE data. Requires the genuine lifted Frobenius labels at primes, not a guess from h alone. With only h, restrict to the first ordinary array.

**M.** A first extra row `Z−X−X′≤1` is redundant. `scripts/spin.py` certifies the shortened coefficient matrix exactly and enumerates 13992 vectors satisfying the four monomial inequalities in `[-6,7]^4`; 647 pass all five and none of these have a negative coordinate. Each row is indispensable **relative to just the other four and the four named monomial tests**: on deletion witnesses in order are `(1,−1,1,0),(−1,1,1,0),(0,−1,0,1),(−1,0,0,1),(−1,0,1,0)`. These are not asserted to pass every other possible inequality or to occur. Single positive coordinate vectors pass, as do `(1,1,0,1)` and arbitrary fully shared `(j,j,j,j)` for j≥0. For instance `(2,0,0,0)` is entire-compatible but fails. This is not simple-zero input, nor a consequence of Artin. In contrast a direct jet test `(h,0;g)` would merely demand Y's holomorphy and was not selected. The last row still contains a strong aggregate divisibility demand and must not be counted as proved by the change of variables.

**R.** The remaining nontrivial task is an estimate on finite convolution matrices. Can the approximate orthogonality of different **prime** columns be transported to the badly conditioned **Taylor** columns with a saving in the n log n exponent?

**P.** Pause this route for a hostile conditioning check. Zoom-out: we have a local conductor/geometry identity, a rigidity theorem and a Frey-height test, and a finite arithmetic obstruction with no positivity assumption. The unbounded determinant problem and the global height inequalities are not solved by these. Do not mistake resolution of a toy code or a local calculation for the 41-file goal.

## 13 / Conditioning obstruction and a late dyadic pivot

**H.** Attack the Gram estimate by controlling the scalar boundary symbol `|f|²+|g|²`. Also revisit the one remaining uncomputed stable dyadic benchmark: normalize a lattice by a trace image rather than by coordinates on a wildly ramified special fibre.

**S.** For a single scaled matrix put `f=1−Rz`, `g₋=(1−Rz)(1+z/R)`, `g₊=(1+Rz)(1−z/R)`, R≥2. Their constant terms agree, and the two g have the same modulus at **every** point of the unit circle. The combined symbol is ≥`(R−1)²`. Yet `fa+g₊b=1` for `a=(R²−Rz−2)/(2R²−2)`, `b=1/(2−2/R²)`, giving bounded jet norm, whereas on the minus side one must reproduce the coefficients of `1/f` by `a+(1+z/R)b` mod zⁿ. Its norm is at most twice the joint norm, so `β₋²≥(Σ_{j<n}R^{2j})/4`. `scripts/boundary.py` verifies equal Laurent symbols, the lift and exact energies for `(n,R)=(4,2),(8,3),(16,4)`. In fact the finite row Gramians differ only at the two off-diagonal entries touching indices 0 and 1: for shift S the linear difference is proportional to `S+S*−S²S*−S(S*)²`, supported on those entries.

**M.** An averaged or even pointwise scalar lower bound cannot deliver the saving by a per-n argument: the lost phase is a boundary term. This is an n-dependent model, not a fixed pair of arithmetic entire functions or an impossibility theorem about their limits. Retain the causal, one-sided inverse matrix, not a circulant approximation.

**R.** Prove that the first row of the true two-block matrix stays at distance ≥`n^{−(1/2−δ)n}` from the span of the remaining rows along an unbounded subsequence (for target 1 this distance is exactly `1/β_n` by Schur complementation). A modulus-only argument would need extra cross-phase information.

**P.** The analytic drive has reached a precise new obstruction. Switch to a complete local construction using traces on the Bolza curve.

## 14 / Dyadic trace-pinning lemma and the Bolza lattice

**H.** Work over a common finite 2-adic extension large enough for semistability, good reduction of the elliptic quotients and the displayed roots of unity. Let L be the stable integral Hodge lattice (cotangent of the Jacobian's Néron model; for a semistable curve the regular dualizing lattice by the usual Picard–Néron identification). It is invariant under all indicated automorphisms. General pinning rule: if a reference lattice M has irreducible residual group action, then any invariant lattice L is a homothety of M. Indeed scale L inside M with nonzero image mod the uniformizer and apply irreducibility and Nakayama. If a double quotient `p:C→E` with good E has deck σ and `1+σ*` nonzero on the residual module, the pullback of a good invariant generator is primitive in L. The maps on Jacobians extend by the Néron property; on differentials `1+σ*` factors through this integral pullback by the trace identity on the generic fibre, so it cannot be zero mod the maximal ideal. This pins the homothety even in residue characteristic 2.

**S.** For `y²=x⁵−x`, let `t=x−1,s=√2,η=dx/(2y)` and use M with basis `e₀=η,e₁=tη/s`. The involution `σ:(t,y)↦(2/t,(s/t)³y)` acts by negative swap, and `(x,y)↦(ix,ζ₈ y)` by `ζ₈ [[1,(i−1)/s],[0,i]]`. The off-diagonal unit has square −i. Mod 2's **maximal ideal** these are swap and a nontrivial unipotent; the latter's unique invariant line is not preserved by the former, even over the algebraic closure. In particular `1+σ*` is nonzero. Quaternion automorphisms from `x→−x` and `x→1/x` have matrices `diag(i,−i)` and `i·swap` in `(η,xη)` up to signs. This is a geometric group calculation, not an identification with Galois inertia.

The two elliptic legs are explicit:

`U=t+2/t`, `V_±=y(t±s)/t²`, `V_±²=(U+2)(U+3)(U±2s)`, `p_±^*(dU/(2V_±))=(t∓s)η`.

They have j=8000 and `Δ_±=16(3∓2s)²(2∓2s)²`, of 2-adic valuation 6. Thus they have potential good reduction (integral j); on acquiring it a good generator is a scalar of valuation 1/2 times the displayed invariant differential, by the weight-12 change of discriminant. The + leg is the quotient by σ, as the coordinates are invariant and solve a quadratic for t. Its pullback is therefore **primitive** by the rule, and is a scalar of valuation **1** times `e₁−e₀`. Consequently

`L=O·2η ⊕ O·√2 (x−1)η`.

Both good legs together have elementary-divisor valuations `(0,1)` in L (unit-scaled columns `(-1,1),(1,1)`). This recovers Bolza's stable scaling cost 1 for η, as opposed to 1/2 for each elliptic generator. In particular `E₁:y²=x³−x` itself has j=1728 and Δ=64, hence also stable scaling cost 1/2 at 2. Its j differs from those of the Bolza legs. All algebraic identities, the residual group of order 6 and the determinant are in `scripts/bolza.py`.

**M.** This avoids the false deduction that two elliptic levels of cost 1/2 simply give a saturated integral basis. The residual trace is what fixes the scale. It gives neither a new independent certification of Galois inertia Q₈ for E₁ nor an identification of the brief's **11/8 one-factor log** invariant. An exploratory disk calculation `t=sT` gives `y²/4=sT+5T²+5sT³+5T⁴+sT⁵`; modulo the maximal ideal the right hand side is `(T²+T)²`, and after subtracting this square the first term at valuation 1/2 reduces after division by s to `T(T²+T+1)²`. This suggests the two residual directions but is not a proof of that log cost.

**R.** Compare a precisely specified one-factor log differential norm with the trace-pinned lattice by resolving the two nontrivial residue directions, not by adding a fixed wild surcharge. An independent route for general wild tails would identify the elementary divisors of trace images when the residual representation is reducible.

**P.** Lock the stable-lattice theorem. Proceed to hostile audit; test sharpness of the code cost and the multiplication defect independently. No affirmative claim for missing arithmetic estimates.

## 15 / Referee round — neglected global consequence and explicit constants

**H.** Use the CM pair simultaneously in two descent groups; one collision chooses at most one bit even for the pair. Objects are subgroups of the fixed E₁² selected by Galois sign characters. Project onto character supports before charging ranks. This produces a count bridge from class-group 2-torsion that does not ask for an upper bound on heights of the points first.

**S.** Let K be a number field of degree d, `a∈O_K` distinct from 0,1,2,3, and `S₀={v|6}`. Set `D₀=d+|S₀|+dim_F₂ Cl(K)[2]`. For good primes let S be those dividing `a(a−1)(a−2)(a−3)` outside S₀. Split them as `S₁` with label 0 or 3, `S₂` with label 1 or 2. For nonbranch P on C_a use the two character classes `α=x(x−1)(x−2), β=(x−1)(x−2)(x−3)` mod squares. The only nonzero parity columns over S are respectively `(1,0),(1,1),(1,1),(0,1)` by label. Negative x-valuation is even by the quintic equation and integrality of a. Thus the union of the two odd supports outside S₀ is the odd support of `x−a`, with one **binary** decision per prime. For a pattern with m₁ and m₂ active labels in the two groups, at most `2^{2D₀}` pairs of square classes occur: the ambiguity in each class is unramified in parity outside S₀, dimension at most D₀ by Dirichlet units and the exact sequence for ideal classes (allowing an extra parity at each exceptional place).

Let `Γ_α={P∈E₁(Kbar):σP=χ_α(σ)P}`; it is the Mordell–Weil group of the corresponding twist over K. For either twist, its mod-2 Kummer map lands in two copies of the group of classes of even valuation away from S₀ and its odd support: E[2] is rational, and at good odd primes the inverse image under doubling of an integral section is finite étale, hence unramified. This gives

`rank(Γ_α × Γ_β) ≤ 4D₀+2m₁+4m₂`.

Use **as a background theorem**, separately from the elementary reduction, the fixed-subvariety quantitative Mordell–Lang bound (Rémond form): for a fixed curve Z in a fixed abelian variety with no positive-dimensional coset, `#(Z∩Γ)≤B^{1+rank Γ}` for finitely generated subgroups of algebraic points, some fixed B≥1. Here take the image of 07b in E₁². It is birational to D by the coordinate ratio and hence has genus 2, not a coset. Each qualifying x gives a point of Z in the corresponding product group, and at most two y. Summing over the **joint** supports gives

`#C_a(K) ≤ 6 + 2·2^{2D₀} B^{1+4D₀} (1+B²)^{|S₁|} (1+B⁴)^{|S₂|}`.

The mask/rank reduction holds before using the theorem; the count uses it, not a new effective version of it. For fixed K this is `O_{K,ε}(exp(ε h(a)))`: `Σ_{v∈S} log Nv ≤ d(4h(a)+log 24)` and only finitely many prime ideals have norm below each fixed cutoff. It is **not** a degree-only bound. `scripts/collision.py` checks 25 binomial identities and 27 nonbranch rational abscissae in its declared box, 27 active events covering all four labels. It does not certify the theorem or the height asymptotic computationally.

For any one of the ten optimal covers, let L be the residue field of a lift of a nonbranch K-point. Then `[L:K]≤4`, and with T as in 06,

`0≤log rd L−log rd K−T/2 ≤ (11/4)log 2 + (1/2)log 3`.

Indeed the local extension is elementary abelian of exponent two; away from 2 its inertia is cyclic of order at most 2 and exactly 2 at a nonzero parity event. At 2, for relative ramification e′≤4 the different exponent divided by e′ is ≤`1−1/e′+v_K(e′)` by the Eisenstein different bound, ≤`3/4+2v_K(2)`. Sum with normalized residue degrees. At `a=ζ_p,p>3` the norm bound in 04 also gives `T≤log(24)`. There is no use here of a Belyi function on the moving curve.

**Explicit ordinary abc variant of 06.** Put `z=U/W`, nondegenerate. At every primitive finite coordinate `min(v(U),v(W))≤3v(3)+2v(2)`: if q vanishes mod the prime, v (the coordinate), `u−v,u−2v` are units; otherwise W has valuation `2v(2)`. At a complex place normalize `max(|u|,|v|)=1`. If `|q|<1/16` then each of `|v|,|u−v|,|u−2v|` is ≥`1/16` (substitute, using `q=(u−iv)²±v(u−iv)+v²` for i=1,2 and `|v|≥15/32` when the last factor is small). Hence `max(|U|,|W|)≥16^{-6}`. Consequently

`h(z)≥6h(x)−C₀`, `rad(z)≤(11/2)h(x)+T/2+C₁`,

`C₀=6 log16+log108`, `C₁=log1050` (five linear norms cost at most half log24, extras log5 and log7, and log6 at 2,3). Thus **only** `h(z)≤(13/12)(rad(z)+log rd K)+C` on the sextic values gives

`h(x)≤13T+26 log rd K+24C+24C₀+26C₁`.

No implicit dependence on K is hidden in C₀,C₁. At excluded inputs the roots or poles of the fixed forms have bounded height. This supplies an alternative restricted numerical R; it does not manufacture an admissible C.

**M.** Counting uses a known fixed-subvariety input, and it does not bound an individual generator. Treating the two elliptic supports as independent would spend two bits at a single allowed collision. Conversely the weighted saving does not remove the dependence on |S|.

**R.** To remove support size in this family it would suffice to bound the *sum of nonempty sign-pattern fibres with their actual intersection sizes*, uniformly by degree. A more operational intermediate target is a bound by degree on the number of occupied sign pairs **and** the ranks contributed by their two twists. For the height route it suffices to attack the explicit sextic test above.

**P.** Freeze substantive results. Complete an adversarial scope/receipt audit rather than adding another hypothesis.

## 16 / Hostile self-audit and last obstruction

**H.** Try to break the survivors by conflating (i) small aggregate derivatives with small prime letters, (ii) constant curves with arbitrary specializations, (iii) stable lattices with unextended ones, (iv) formal orders with actual zeros, (v) pointwise Euler information with a uniform analytic inverse. No further input than the pinned archive, stated controls and independent mathematics has been read.

**S.** `scripts/referee.py` binds the 41 exact `Statement` and theorem starts. It independently tests the projective four-word parametrization; period of `3+4=7`; the boundary rank-two identity; and **12545** rational coefficient triples for k=1,…,5 in the explicit 3-adic ring `π³+3π²+3=0`. The equality `h=3^k/π=−3^{k−1}(π²+3π)` permits exact valuations by three distinct fractional parts. The stable acceptance tests match `v(a),v(c)≥0, v(b)≥1−k` on the rational base. The first derivative control assertion in this referee script mistakenly inserted the raw velocity rather than the log projection: corrected to `(0,80/31,5/2)` for `1+31=32`. A genuine sharp disproof of the stronger R in 02 follows. For `1+p=p+1=c` prime p with `p≡−1 mod 2^j`, a nonzero W forces `|t_p|=|D(c)|≥2^{j−1}` by divisibility. The classical least-prime theorem in arithmetic progressions (Linnik, used here as background) supplies such p bounded by `C·2^{Lj}` for an absolute L, with c→∞. Thus a uniform `c^{o(1)}` bound for **individual** prime velocities fails even on triples with `rad(pc)≥p`. This does not contradict the log-velocity result. The obstruction is the unnormalized large-prime coordinate; no rescue by invoking abc on this example.

**M.** Audit conclusions:

- Triple transfer: all Archimedean assertions in 06 are for totally real discriminants or general j-heights. In the stress example `M P(x)+1` the labels *at finite coordinates* omit the homogeneous factor v at ∞, which can carry the full denominator; the example is not a small-discriminant counterexample. The real test is safe by positive definiteness. Formula 15 uses `u−iv` with i the integer label 1 or 2, not the imaginary unit. c4 computations on E* are not on the given input models.
- Geometry: the trace-pencil classification is over a geometric generic parameter, or for fixed D away from unspecified finitely many exceptions, not an assertion about each p. In the five-double case every full V4 marking is available when D may be the corresponding fixed curve; the ten markings need not be ten distinct abstract curves. All tame discriminant comparisons are for point residue fields, not the total covering curve. Rank counting in 15 takes a named fixed-subvariety theorem as an input. No degree-only uniform count follows.
- Stable lattices: the ternary tests concern intersections **after** stable extension, the centre weight was defined explicitly rather than identified with every log norm, and the integer rounding loses information. The Bolza lattice calculation uses the standard functorial semistable Picard–Néron cotangent identification (one may resolve a thick node by a chain, which does not change regular dualizing forms). `1+σ*` not zero mod the maximal ideal is essential. The cost `11/8` remains a supplied control only. No positive- or negative-prime adjoint Selmer sizes were calculated.
- Analytic: the 03 and 09 counts are finite group statements. In 10 the normal-field ERH implication can be justified without assuming the unknown Dedekind theorem: use only cyclic subgroups H, for which `ζ_L` is a product of the abelian factors over `L^H`, all holomorphic in the strip. Off-line every order then vanishes on those inductions; by restriction to each cyclic subgroup this determines every class value of the virtual order character. The shell test is stronger than positivity, not proved; no analytic constant was estimated by a finite sample. `b_h` has real zeros but no nonreal ones. The phase obstruction of 13 is per-scale only. In 11 the ζ factor is completed with both poles removed. Theta truncation bounds the coefficient **horizon**, not the cost of evaluating the integrals. No assumption that equal critical ordinates correspond to a single spin constituent. A common zero of ζ and U is sufficient to cause jet growth, **not** sufficient to give a pole. In 12 the deletion witnesses only pass the stated subset of inequalities.
- Limits of simulation: all symbolic scripts use exact arithmetic and sample finite consequences; mathematical proofs and standard theorem inputs are not machine proofs. The notebooks' numbered candidates use local notation. Early trial hypotheses and corrections remain visible. No external priority, publication, worker or Lean validation claim.

**R.** Highest leverage: sub-half-log growth for the ζ/U arithmetic Gram matrix; the single-slope Eisenstein-cube estimate; and an extension of the exact Swan-to-lattice calculation to simultaneous wild tails without assuming independence of approximations. Secondary targets: two directed imbalance tests for A5 and five for spin, point-height control on the fixed CM adjacency curve, a logarithmic comparison at 2. No hidden blanket theorem stands in for these.

**P.** Package as List B (manual proofs, explicit dependencies, exact computations, conditional implications) vs List A (unsolved inputs, hostile audit and noncoverage). Verification receipt and digests at closure. Previous script count at 12 was shorthand for the principal checks; the final inventory is authoritative.

## 17 / Audit exception — resolving the multi-tail R and recovering jumps by one tame quadratic

**H.** While checking that 08's restriction to k=1 was not an artefact of a short basis, a Hermite interpolation identity resolved the *separated* version of the residual question in 16. This warrants reopening that item. Let F be any finite extension of Q₃ of absolute index e. Choose N≥1 integral centres `a_i` distinct mod the maximal ideal, positive integers `k_i`, `m_i=2k_i`, units `u_i,v_i`. Let B be integral with unit leading coefficient, `B·∏(x−a_i)` squarefree modulo the maximal ideal of degree `2b+1` or `2b+2` for b≥1. Form

`C: y²=B(x) ∏_i [(x−a_i)³+3^{2m_i}u_i(x−a_i)+3^{3m_i−1}v_i]`.

Write `r_i=3^{m_i}t_i`, `t_i³+u_i t_i+v_i/3=0`. Use the stable lattices as in 08 and define `L_j(F)` by intersection with the F-space. Define **intrinsically** `T(F)` as the torsion submodule of the cokernel of `Sym² L₁(F)→L₂(F)`. Equivalently saturate the image in its generic span first. The question: does this *one inclusion*, without labelling its basis by the tails, hear the jumps of the separate trace-free Artin permutations `V_i`? No assumption that the splitting fields are independent.

**S. Theorem.** Write `J_i=Swan_F(V_i)/2`. The elementary lengths of T(F), with zeros suppressed, are

`e k_i − ceil(J_i/3)`.

After **any totally ramified quadratic extension** F′/F the elementary lengths alone recover the unordered pairs `(k_i,J_i)` over the original F, including unramified tails and repetitions. This uses no determinant-positivity or global height hypothesis.

**Proof.** The unit coefficients do not change the local argument of 08: the inner cubic is now `X³+3t_i X²+(u_i+3t_i²)X`, separable in reduction, and the discriminant of the t-cubic `−4u_i³−3v_i²` is a unit, giving at most an unramified quadratic resolvent. Thus `w_i=m_i−max_{s∈F} min(m_i,v(r_i−s))` satisfies `J_i=3e w_i`, with `0≤J_i≤e` and either `J_i=0` or `3∤J_i`. The same local annular calculation gives thickness k_i. The outer component has genus b, the N inner components have genus one (the other factors are units there), exhausting `g=b+N` by RH. Any possible additional rational components impose no further pole tests here: more explicitly, on the marked base the discs join the single outer component by N disjoint open annuli since centres are distinct in reduction. On each intervening annulus `0<v(x−a_i−r_i)<m_i` the cover after extension is the connected square-root annulus of half the length (unit constants can be made squares and the other unit factors have convergent square roots). This gives a connected star already; any further stable rational component would require an additional edge branching or a positive-genus or cyclic addition. The outer component is smooth after removing the square factors, and the tails have separable smooth reductions. Thus only the specified components are needed. For lattice membership one can also use the two endpoint inequalities directly along each annulus: the order of a polynomial times a power of η is the minimum of affine functions of depth and so has no smaller interior value.

Set `η=dx/(2y)`, `D=∏(x−a_i)` and `l_i=D/(x−a_i)`. Degree one consists of `pη` with `deg p≤g−1`. The outer test means coefficients integral. The inner tests are `v(p(a_i))≥k_i`, since `v(r_i)=2k_i−1/3>k_i`. Hence a basis for L₁(F) divided by η consists of `3^{k_i} l_i` and `D x^j` for `0≤j<b`. The generic degree-two image consists of `pη²`, `deg p≤2g−2`; only this span enters the torsion. Outer integrality again means coefficient integrality. The inner test is exactly

`v(p(a_i)+r_i p′(a_i)) ≥ 2k_i`:

higher Taylor terms already have order ≥`2(2k_i−1/3)>2k_i` and the variable displacement from the root has order `2k_i`. A polynomial in the product lattice instead has `v(p(a_i))≥2k_i` **and** `v(p′(a_i))≥k_i`. These latter constraints are also sufficient: the products include `3^{2k_i}l_i²`, `3^{k_i} D l_i`, and `D² x^j` for `0≤j≤2b−2`. Their unscaled versions give unit triangular value/derivative blocks at each `a_i` and all residual multiples of the monic `D²`. This proves independent integral interpolation; it is not statistical independence.

For each i project the saturated stable condition to its derivative coordinate. The attainable derivative ideal is exactly `v(c)≥w_i`, by the best-approximation argument of 08; the value-coordinate kernel is already a product-lattice condition. Modding out the products therefore gives `⊕_i ϖ^{ceil(e w_i)} O_F / ϖ^{e k_i} O_F`. This proves the displayed elementary lengths. After tame quadratic base change w_i is unchanged: for a ramified tail the cubic remains disjoint from that quadratic after the unramified step, and averaging a quadratic approximant with its conjugate fixing t_i cannot decrease precision (2 is a unit). In the unramified case w_i stays zero. Equivalently use the unramified approximation argument of 08 and then average. Each resulting length

`l=2e k_i−ceil(2J_i/3)`

is strictly positive; `k_i=ceil(l/(2e))`. Set `h=2e k_i−l`; then `J_i=0` if h=0, otherwise `J_i=floor((3h−1)/2)` because positive J_i is not divisible by 3. No matching of two noisy spectra is necessary. This is the inverse, not just a bound.

**M. Sharpness.** The original spectrum alone can really fail. Take `F=Q₃(π), π³=3`, `a₁=0, k₁=u₁=1, B=1+x²` and either `v₁=1` or `1+π`. Put `t=−1/π+z`. The shifted cubic has coefficients `1,−3/π,1+3/π²` and constant `−1/π+(v₁−1)/π³`. The latter has F-order −1 or −2, all other coefficients integral with linear unit. The root z therefore has fractional F-order −1/3 or −2/3 and cannot be approximated more closely by any base element. Hence `J=1,2` respectively. Both original torsion lengths equal 2, but after the tame quadratic they are **5 and 4**. `scripts/multitail.py` verifies the shifts, Hermite/Smith product colengths `6,15,18,24` for four models, and 28000 allowable decoding tuples (e≤100,k≤8). The first appended script pass needed a missing symbolic expand import; no condition was relaxed.

**R.** The next case really outside the proof: two centres **not distinct modulo the maximal ideal**. For example take `a₁=0,a₂=9,k₁=k₂=2,B=1+x²` with independent units over a fixed 3-adic field. Is the multiset of original jumps determined by T over the tame quadratic when the depths and collision tree are held fixed? The unit Hermite blocks no longer apply; a computation of a cross-term or an explicit indistinguishable pair would both be decisive. No general assertion for nested clusters.

**P.** This supersedes the separated-tail R of 08/16. Close on the constructive recovery theorem and the explicit one-level counterexample. Maintain the negative verdict on the global inequalities.

## 18 / Boundary check on the proposed collision test

**H.** Before handing off 17's example, try a second coordinate chart. In fact the two centres 0,9 with the displayed k and B do **not** yet force a joint approximation problem.

**S.** Set `x=9t, y=3⁶Y`. Now `Y²=(1+81t²)∏_{a=0,1}[(t−a)³+3⁴u_a(t−a)+3⁵v_a]`. In the middle Gauss valuation the residual normalization is the rational double cover branched at 0,1; two elliptic tails attach there. The original exterior chart has rational normalization branched at the two roots of `1+x²`; on `0<v(x)<2` the double cover is two separate annuli, since the local form is `x⁶` times a square after extension. The exterior rational component has two attachments and contracts, leaving the middle component with a self-node and two elliptic tails (total genus 3). This description also follows by the tame double cover of the marked base with the two clusters and splitting even edge; no extra branch on that edge. With `ν=dt/(2Y)=3⁴ dx/(2y)`, the middle condition is coefficient integrality in t. On the exterior it implies integrality automatically: `v(t)=−2` and `v(ν)=4`, while degrees in the two generic product spans are 2 and 4. On each connecting annulus the log order along the skeleton is the minimum of affine functions and has no worse interior minimum. Thus exactly the same Hermite proof works in t with **relative** `k'_1=k'_2=1`, and the original Artin jumps (the scaled t-cubics are the same). This is a chart calculation for this configuration only.

**M.** The nonunit determinant in the original x-chart was not an intrinsic obstruction. Do not rank this specific 0,9 case as a missing theorem. A real obstruction to applying the proof directly is a cluster centre not defined even over the unramified base, or an intermediate component imposing additional nonautomatic interpolation conditions.

**R.** New sharp test: take a wild cubic orbit of centres `a_i` satisfying `a_i³+3⁴a_i+3⁵=0`, and put `B=1+x²`, `m_i=4` and the same unit choices `u,v` for the three inner cubics in 17. The product is rational over the base, the tails separate only over the wild centre splitting field. Calculate T after tame quadratic and determine whether it distinguishes the inner jumps over that splitting field when u,v vary (or produce an explicit collision). The derivative-ideal projections are no longer labelled by base centres. This is a residual question, not an asserted obstruction to every method.

**P.** Finalize the package. Retain 17 as the proved main assertion, not an unrestricted classification.

## 19 / Closure

**H.** Freeze the separation between manual proofs, finite receipts, and unproved analytic or height inputs.

**S.** Final independent-process replay: all **16/16** scripts exited 0 with empty stderr using the offline command in `FINAL_REPORT.md`. Script bytes and raw stdout hashed there. Checked all 41 archive `Statement` start lines against the scope table and all 16 script digests against the table. `MINING_INDEX.md` contains nine ranked entries. Initial final-package privacy scan: zero matches. The four Markdown files and the scripts directory are the entire package.

**M.** No global bound has been silently promoted from a reduction. The controls distinguish original given data, transformed packets, fixed-target geometry, and actual versus formal divisors. Neither computation of the full high-conductor jet arrays nor a proof of their limiting estimates was performed. This is mathematical research, not formal verification.

**R.** Final residuals R-J, R-F, R-W are specified in List A1. In particular the multi-tail problem still open is the ramified-centre version, not the separated case proved in §17.

**P.** Stop with the reusable package. No persistent process, publication or external follow-up.
