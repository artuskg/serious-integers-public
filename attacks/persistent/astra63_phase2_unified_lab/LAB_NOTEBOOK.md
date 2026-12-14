# Astra Phase 2 · live discovery notebook

Round 1 · 2026-12-12. Historical clean-room work is sealed. All scripted mathematics and verifier runs here are offloaded. No inference from elapsed effort. Labels H/S/M/R/P mean definition / stress / autopsy / residual / decision.

## 01 — Primitive planes, not a norm of an arbitrary generator

**H.** For a squarefree level and normalized rational weight-two newform use the saturated rank-two absolute parabolic cohomology plane of the optimal elliptic quotient. Forget the period normalization of each relative Manin symbol, saturate on closed cycles, then take the absolute alternating cup. This targets PET-REP, SF and the Frey/height bridge. The projection quotient is a deduction using squarefree congruence equality, not the definition of the plane.

**S.** GP pilot: at 30, 37, 210, 231, 2310, 2534, 2357 the absolute cross entries after `mslattice` on the first class were 2, 2, 48, 20, 3840, 480, 70. `msfromell` gives a vector containing two rational directions, not a two-column matrix; a direct vector call to `mspetersson` was rejected, use the two-column rational span. Pilot floating modular-degree output is not evidence.

**M.** Absolute and relative saturation differ already at 30. A pair of independently primitive real eigendirections can miss index 2. Cup equality alone is not an upper bound. B01 and the squarefree congruence theorem in the BIG4 report are distinct inputs.

**R.** Control primitive determinant growth for a genuine Hecke eigenspace without its degree or periods. Test directly by sweeping actual conductors through the anti-dyadic control.

**P.** Build exact cup census plus an independent sign-projected coefficient-order calculation.

## 02 — Complete bad-prime Satake coordinates on an Atkin–Lehner sign sector

**H.** Fix the target sign character ε; first apply the unnormalized Walsh projector, then use first-coefficient rows (not operator words). For each p dividing the level put x_p=a_p(h) on raised packets and x_p=−ε_p(p+1) on primitive packets. In both cases the generating series of p-power coefficients is (1+ε_p pT)/(1−x_pT+pT²). This defines a commutative integral first-row calculus even though the corresponding bad operators do not commute with the signs.

**S.** On a raised block the signed eigenvector is h+ε_p p h(pz), giving the numerator; on primitive blocks cancel it exactly. A difference of two same-sign forms has identical vanishing order at every cusp, so the distinguishing Sturm threshold drops by the cusp count in characteristic zero.

**M.** This does not assert simultaneous integral sign splitting, and an unrestricted all-cusps word need not be a projector. Losing a factor 2 per sign is allowed; losing a factor per word is not.

**R.** Can sign-sector first-disagreement products and the true multiplicities give a non-circular, strictly better growth bound? Can cancellation among different first-row products shrink the order further?

**P.** Pursue along with the primitive planes and a signed analytic analogue. Sources: BIG4 §§3–5,9; sparse polar §§4,6; Coach §§1.2–1.3; BIG5 §2.5; fixed-curve B2–3; Laguerre B1–4; cross-mining §§1–2.

## 03 — Norm trick, all residue characteristics and all sign subcubes

**H.** Fix a subgroup U of Atkin–Lehner signs of size C, not necessarily the whole group. Work on its target eigenspace with the infinity-integral lattice. Consider the product over all cosets in the map down to the level-one j-line, but strip content at **each** cusp separately before reducing. At width Q the factors after common scaling are the translates (h|W_Q)(ζ_Q^j q^{1/Q}).

**S.** If the primitive reduction at infinity first appears at k, the C selected cusp packets each contribute k to the product's q-order. Unselected packets are made primitive separately and contribute at least 1. Even where all Q-th roots collapse modulo a prime, the product of the first nonzero monomials is nonzero. Level-one weight 2ψ forces C k+(τ(N)−C) ≤ floor(ψ/6). Thus the sign prefix spans the **integral** dual up to b=floor((floor(ψ/6)−τ(N)+C)/C). The sign response d divides m by restriction; m divides C d by lifting with the unnormalized sign sum and B01.

**M.** Universal integral Sturm compression is not an infinity norm bound. A full rectangular list uses labels at every width and need not fit a weighted window. A chosen subcube can be moved to the largest widths by W_N. The T1 tilt fails Hecke stability and hence cannot spoof the scalar Euler algebra on this slice.

**R.** Seek short solutions on the compressed sector, then transport with exactly one sign factor and no further loss. Compare HNF indices against saturated cups.

**P.** Use a rough-number filtration: if competitors agree before p, their coefficient columns through b are determined by the p-rough ones. Hence the first disagreement primes inject monotonically into the least prime factors of 2,…,b. This should give log m ≪ b log log b, rather than g log B, by elementary upper sieve. No claim to beat stronger non-row modular-degree estimates.

## 04 — Pole-locked sign packets, not a fixed-width short filter

**H.** Use exact Laguerre dilation κ=4→3 via the binomial kernel, then a second phased binomial window centered on z/|z| for candidate poles z of the meromorphic quotient. The candidates come from its entire Hecke denominator, not from knowledge of which poles survive. This is an analytic companion to all-cusp sign compression: a known external set of potential characters, and coherent selection before taking norms. Require decay along a subsequence for each fixed angle separately, not a uniform minimum.

**S.** A nearest interior pole dominates at its angle. With no interior poles, deform the coefficient circle locally through one boundary pole; elsewhere the binomial factor decays exponentially. An isolated pole of order m produces a nonzero constant times n^(m−1) on the boundary. Multiplication by (1−z)^d removes high-vertical polynomial growth under entirety. For the *same* independent-circle or fourth-root phases used in the 5/3 obstruction, the diagonal at κ=3 can instead be bounded by a discrete Sobolev embedding: K_j(−u)=L_j(u)−L_{j−1}(u), derivative −L_{j−1}(u). Thus both L² costs are O(sum |weights|²) for the e^(−u) measure, supporting decay by averaging.

**M.** A short fixed-order filter at κ=4 cannot implement this triangular dilation. A fake with a natural boundary might pass; a meromorphic continuation and reflection are essential. A patched Euler product can pass analyticity in the right half-plane but fail reflection. Do not infer functional equations from the statistic.

**R.** Prove decay at every fixed prescribed denominator angle for the genuine doublets by arithmetic cancellation. Verify the phase-law bound and replace a growing filter with a finite search over a fixed compact set if useful.

**P.** Push to a full dichotomy, exact finite kernel cost and stochastic reversal. In parallel test a quantitative PET↔THETA correction via the Frey period area and the refined depth-two different ledger.

## 05 — Cross-place bridge by squaring the two odd sides, not by changing the receiver

**H.** For ordered primitive a+b=c, b odd, put H=a+c, Q²=largest square divisor of H, s=H/Q². Write J for the odd contact score with gcd(16,k) on ac and 2 gcd(8,k) on b. The known depth-two identity gives ℓ=(log λ_line)/8=log H−log R−(log s)/4+(J+log μ)/16+O(1). Use the *different* rational triple b²+4ac=H². Its only extra odd conductor is rad H. This is a specific PET→THETA construction, not the same-field/primewise argument.

**S.** The numerator b+2√(−ac) has ideal ∏𝔭₊^(2k), so A·S₊⁴=(b+2√(−ac))² for S₊=∏_{k odd}𝔭₊. Thus μ≤min(Q⁸,s⁴); in particular μ=1 when H is square. Let T=H/(rad H·Q)≥1. With R'=R rad H the *exact logarithmic correction* to log(H²/R') is

    ℓ = log(H²/R') − (4 log H−J)/16 − log T − log(Q⁸/μ)/16 + O(1).

All three displayed subtractions are nonnegative, since exp J≤ac b²≤H⁴. This is the key cancellation: even the cruder rational witness μ≤Q⁸ suffices. The area formula for the optimal Frey quotient of the *transformed* triple turns the first term into minus log of its unnormalized minimum Petersson pairing times its conductor, plus the elliptic aspect log and O(1). Repeating the odd-square operation if needed increases v₂ of the even term by two each time and never decreases the rational defect. Thus PET on a restricted semistable family controls the absolute THETA line at depth two, with explicit credit, not just its class surplus.

**M.** The transfer is directional. The original Frey curve alone need not pay the correction. This is not a proof of PET or of the freely varying depth estimates. The cross-place equation in Z is essential: S1b's height shift cannot be paid prime by prime. Frobenius can multiply a monomial height without increasing the radical; no positive-characteristic PET claim.

**R.** Does the sign of this explicit correction persist in depth n? Analyze next ramified support by norm down from the preceding quadratic tower. Seek PET *with the displayed credit* instead of the full strength of PET.

**P.** Prioritize this bridge, and look for a way to use the credit to get a strict improvement over any given exterior modular-degree exponent. Census finished 952 levels and 3045 classes; extrema 2130n (absolute m) and 1290h (m/N², m/g²). Projected sign-sector tests started.

## 06 — Tangent dilation tuned exactly to the 5/3 saddle

**H.** Improvement of 04. No shift, no (1−z)^d needed. Take an angular parameter ξ of modulus one, ξ≠1. Put w=4ξz/(5−z), s=2+3w/(1−w)=2+12ξz/(5−(1+4ξ)z). B_n(ξ) is the z^n coefficient of the *raw* L(s). In κ=4 coordinates this is w₄=3ξz/(5−(1+ξ)z). At ξ=−1 this is **literally (−3/5)^n times the previous raw κ=4 Laguerre row**, the same log m=(16/15)n saddle, now exactly at the random boundary. The parameter 4/5 was chosen for this, not fitted.

**S.** In κ=3 coordinates the weights are ξ^j binom(n−1,j−1)(4/5)^j(1/5)^(n−j); their squared ℓ² norm is O(n^(−1/2)). The disk maps into Re s>1/2 and touches the boundary only at z=1. A nearest interior pole in the κ=3 disk, radius r and angle ξ, has unique nearest preimage 5r/(4+r)<1. A pole on the line (if no interior pole) likewise has unique nearest preimage 1 when pointed there. Meromorphic continuation past the compact disk is automatic for fixed ξ≠1. A pole of any multiplicity thus contributes a nonzero polynomial times a positive exponential base ≥1. Entirety instead gives exponential decay on every fixed ray. Thus merely liminf |B_n(ξ)|=0 separately at each angle of a zero of the *external* denominator G in Re s≥1/2 suffices. No uniform-in-height estimates, spacing assumptions or finite-R poles needed. Reflection supplies the other half.

**M.** A single angle, including −1, does not see every critical-line pole. Conversely the same countable test passes for independent random phases by the Sobolev diagonal and Borel–Cantelli on dyadic n, precisely because the random model lacks the required meromorphic continuation. This changes the arithmetic target from exponential cancellation to a fixed-ray weak decorrelation test rather than proving it.

**R.** Establish the fixed-ray liminf via an arithmetic estimate on the prime/cofactor sum. Derive a residue calibration from the one-sided Booker bound; handle large multiplicities without claiming separation.

**P.** Use a literal finite cutoff, add exact spin/decoy checks, compare radial mass and cross signs. Sign census finished 34 levels / 210 targets.

## 07 — Global log-residue conductor section, arbitrary depth (principal breakthrough of this round)

**H.** Let X/Q be a fixed smooth curve with a map t:X→P¹ branched only at 0,1,∞. Let ω and uω be regular differentials on X, as for the pullback of dv/T³, v dv/T³ on the quartic. If P lies over a rational ordinary value A/C (coprime) in a number field L, take

    x = (K C/rad(A(C−A)C)) · (ω / dlog(t/(1−t)))(P).

Here K is a fixed clearing constant of the cover and the two differentials, independent of the point, its field and its height. Use either sign when ordering the integral triple. This is an explicit candidate in I₁, not a norm assumption.

**S.** On the finite t-chart the ratio is regular and vanishes on the reduced fibre over 0 and 1, since dlog has a simple pole with nonzero residue. On the 1/t-chart divide the ratio by t; t·dlog has simple poles over ∞ and 1. Same statements for uω. Algebraically the ratios are integral over Z[1/K,t] or Z[1/K,1/t]; their powers are divisible by t(t−1), respectively (1/t)(1/t−1), up to integral regular factors since the maps are finite. Thus after fixed clearing, before dividing by the radical, both C times the ratio and its u-multiple are integral at every place, and vanish modulo every prime above a contact (use A instead of C at infinity). Subtracting v_w(p)=e_w leaves ≥1−e_w≥−d_w, exactly the inverse-different condition. At the archimedean places stay on one of two unit charts: the ratios are bounded, so ||x||₁ ≪ max(|A|,|C|)/rad. No field-discriminant estimate assumed. At the finitely many zeros of ω use a fixed alternative differential or handle the finite rational images separately.

**M.** A rational base coordinate is necessary in this version. For the whole fixed lift tower X_n, a rational postcomposition β(z) with all branch images in {0,1,∞} is allowed: use a fixed Belyi polynomial on the finite Galois-stable branch locus of the projection to the rational z-line. The construction does not request a height-bounded Belyi map for moving curves. Ordinary rational abc or quantitative PET on rational postcomposition values would give the full absolute estimate, even m=1. No uniform effective intercept at varying n is claimed. No contradiction with unbounded surplus E_m, which is measured relative to h−D, not to zero.

**R.** Obtain the subpower bound for this *explicit* witness on the restricted images, ideally with a smaller radical than the full composed triple's bill and with controlled constants. Need determine how tautological the bound becomes across unbounded depths; distinguish the construction from assuming abc.

**P.** Check the n=2 formula directly. With y=1−u⁴=φ(v), z=φ(u), φ(r)=(1−r)²/(2(1+r²)), T⁴=1−v⁴, ω=dv/T³, set D=2T/(1+v²)·u^(−2). Direct differentiation gives (ω/dz)/D=−(1−2z)/(16z(1−z)). Thus D⁸=Θ and x⁸ is on the **rational** Θ-line for every rational postcomposition. At depth two β=4z(1−z) should recover exactly the odd-square bridge of 05; push the differential recurrence to all depths.

## 08 — Remove Belyi from the section; exact dyadic and archimedean depth-two ledger

**H.** Use any primitive squarefree homogeneous F(A,C) of degree d vanishing at the branch values of z:X→P¹. Put x=K·F(A,C)/(C² rad F(A,C))·(ω/dz)(P) on z=A/C. On the second chart F(1,s)ω/ds differs after homogeneous scaling only by sign, s=1/z. The residual local pole of d z at infinity is thereby eliminated without a height charge. The proof of 07 carries over verbatim with F in place of t(t−1): the section naturally lives over O(d−2), not O(d). Its absolute norm is ≪ H₀^(d−2)/rad F for H₀=max(|A|,|C|). Only the arithmetic bound on this latter quotient needs Belyi, not the witness. If β postcomposes this fixed branch set to {0,1,∞}, the distinct factors in the homogeneous numerator × denominator × difference have degree deg β+2 by Riemann–Hurwitz. The extra factors cost H₀^(deg β+2−d), cancelling exactly under abc.

**S.** The n-step tower is geometrically integral by total ramification above z=0 (the next z_i=1−u_i⁴ again has order one). For n=2, F=A C(C−A)(C−2A). Substitution z=−a/b recovers x=±D H²/(16R′) before clearing, D=2T/(1+v²)u^(−2). Take K=16. At 2, u,v,1−2y are units; v₂(y)=3+v₂(ac)/2, v₂(T⁴)=3+v₂(y)/2>4. Hence D/R′ integral there. At infinity |D|max(1,|v|)=8^(1/4)|1−2y|^(1/2)|y|^(1/8) max(√|v|,1/√|v|), with |1−2y|∈[1,3], |y|=8b√(ac)/H²≤2 and max(|v|,|1/v|)≤1+√2. At odd contacts ac,b the normalized pre-radical orders are k/16,k/8, respectively. At H they are k/2,2k (verify the ± labelling before handback); at 1−2y the v-pole correction is exact.

**M.** A point over a rational exceptional z where the ratios vanish is not a witness; handle finitely many exceptional fibres separately, not by calling zero short. The depth-two checks use negative z and b odd. A fixed d can be large; no claim of a uniform Belyi complexity bound.

**R.** Quantify derivative surplus at all depths as a signed conductor/radical cancellation in an explicit rational branch form. The lower depth recursion should yield equivalence of qualitative abc, Frey PET and all-depth absolute I₁ tests in one prescribed differential direction.

**P.** Merge with compressed integral selector inequality, track the elliptic aspect and orient dyadic iterations. Tangent experiment completed: actual prime shell [362218,724434] at n=12 has signed power ~408·10^(−9) vs diagonal ~4523341·10^(−9) on ξ=−1, but cofactor-inclusive shell ~67287 vs 5932738 and full truncated cross term positive. No infinite-sum inference.

## 09 — Aspect cancellation and an optimized rational direction

**H.** Sharpen 07–08 to a pointwise inequality with **no log-aspect loss**. At dyadic-low primitive triples apply the odd-square transformation first until semistable. Use δ_f = min nonzero unnormalized Petersson pairing.

**S.** Correction to 08: at p|H on the u-pole branch, v(T)=k, v(1−2y)=−4k, v(u)=−k, so v(H²D)=k, not 2k. The other branch gives k/2. Thus the maximal rational denominator at odd p for H²D in I₁ has exponent ceil(k/d), with d=16,8,2 for ac,b,H respectively: the normalized different is 1−gcd(k,d)/d at the restrictive branch. At 2 the raw order is 9/8+v₂(ac)/16, and the different adds between 0 and 5. This gives an additional height credit W=2^(v₂(ac)/16)∏_{p odd}p^(ceil(k/d)−1) on contact primes, up to constants.

For r=b²/H², |y|=4√(r(1−r)); its eighth root absorbs **all** of L(r)=1+log(1/min(r,1−r)). For *any fixed cover* t, the ratio in 07 vanishes at all three marked fibres in its appropriate chart, including after multiplication by u, so the same argument supplies O(L(r)^−1) by compactness and a positive vanishing order. A boost r→(1−2r)² has defect multiplier at least 1/|1−2r|, since the only new radical divides the small difference. L(next)≤L(r)+2 log(1/|1−2r|). Thus quality/L is preserved up to an absolute factor; v₂ increases by two **only when both current odd terms are the squared hypotenuse and the unsquared odd input and the even term is a summand**. If the given even term is the result of the positive sum, use the signed representation with odd hypotenuse, or handle the initial reordering explicitly. Then δ_f ≍ L/frey-size. Consequently ||x||₁ ≪ 1/(N_* δ_f*) for a designated semistable rational full-two-torsion Frey target; at depth 2 even 1/(W N_* δ_f*) for the optimized witness.

**M.** This is not an equality and may have massive slack. No use of a known upper bound on degree. Need check the even-result case: odd a,b, even c; use (a+c)²=b²+4ac and new odd H; the new defect factor is H²/(c·rad H)≥1, and r=b²/H² gives L(r)≤2L(a/c)+O(1). Works for all orientations by sorting the small odd input. Cases a=b=1 are bounded exceptions if a difference vanishes.

**R.** Transfer subpower bounds on the compressed-order response only along the resulting family of t-values and boosts. Prove genuine savings not forced by the section's definition.

**P.** Include the pointwise bridge and the actual 210-target calculation. The tangent calibration is independent and does not require this bridge as a premise.

## 10 — Every all-cusp rectangular prefix is saturated, even at 2

**H.** Upgrade §03 from the target sign space to the full unrestricted U-window. Use the lattice Λ_U of rational forms integral at all W in the chosen subgroup U of size C. This is the right dual of the full U-row order, not a tacit assertion W preserves infinity integrality.

**S.** A short-prefix defect gives a nonzero kernel modulo some prime ℓ on Λ_U/ℓ. It is U-stable for a rectangular window. The commuting involutions have a simultaneous eigenvector in this kernel even for ℓ=2 (take successive invariant eigenspaces; no semisimple splitting needed). Some full expansion is primitive by definition, so **every** U-cusp packet is primitive with the same initial order. Apply §03's content-normalized product to any rational integral lift. For length b_U=floor((floor(ψ/6)−τ(N)+C)/C) this is impossible. Hence U-rows through b_U span the whole infinite U-row lattice integrally. It contains the one-cusp infinite rows, so for a rational elliptic new target the **unrestricted primitive response is m at that short prefix** by B01 and squarefree congruence equality. A translate W_N U has the same target. This avoids an attempted geometric proof through the two special-fibre components or lower-level traces. The same proof for plain ℓ works also with nonprimitive packets outside U by stripping content.

**M.** The small prefix controls *response*, not its lift height. A weighted cone contains this rectangle if the smallest width in the translate times κ is ≥ b_U. At κ=1/3 this does not follow in general. No claim for invisible components in a non-group mask.

**R.** Bound the target-specific representative cost of this compressed exact system, rather than searching merely for rank or shifts of the denominator.

**P.** Exact rectangular height experiments: (1290h,2130n,1938b,2310o) attained (1324,850,806,39); under the squarefree equality these are unrestricted minima by dual certificates. At 222e the symmetric minimum is 89, but a genuine unrestricted witness attains height 44, response 2484. At 210e heights 6 vs 3. Both remove the last factor 2. The orientation simplification for §09: always use 4ac + b²=(a+c)² with b odd (even term in a or c), H∈[c,2c], R′=R rad H, so the defect does not decrease, v₂ increases exactly by two, next aspect at most twice the old plus log 4. No difference step needed.

## 11 — Polynomial coefficient horizon, trace amplifier and hostile checks

**H.** Compute each tangent packet as the last coefficient of the *causal* Taylor quotient U/(G γ) at the pointed disk, γ the completed doublet factor. A small common input circle around z=0 stays in absolute convergence. Split each entire induced completion at Mellin height 1, moving the outer integration line to n+O(1). Degree 12 costs exp(6n log n+O(n)); a coefficient horizon n^(6+ε) absorbs this and any fixed exponential cost of the causal inverse on the small circle. This uses the authenticated Hecke numerator/denominator and reflection; it is not a reconstruction from an arbitrary patched raw Euler prefix.

**S.** The tangent inverse is w₄=3ξz/(5−(1+ξ)z); signed Sobolev costs in the κ=3 basis are bounded by the ℓ² norm of a binomial mass. For fourth-root phases only fourth-power-free classes couple. Cauchy with weights b^−2 on m=a b⁴ and removing prime factors of b from a yields a convergent ∑b^(−2+ε). No Rademacher precision is silently claimed. On the modular side a low-frequency Petersson frame on the span agreeing through X bounds its dimension by the reciprocal target harmonic mass times a uniform signed-packet norm. Each good p≤√X contributes ≥3/4 before the exponential factor via t+(t−1)² at p,p². The signed algebra and the rough-number injection are independent of that trace estimate.

**M.** A prefix patch identical through any finite horizon can lose the functional equation. A meromorphic virtual with a divisor on the reflected side has no automatic pass. Boundary analytic decay is a consequence of a fixed-angle compactly contained image away from infinity and not of truncating the global Parseval series.

**R.** Arithmetic fixed-direction decorrelation; subpower cap on a sufficiently large sector; explicit height credit along the rational image rather than all triples.

**P.** Standalone verification passed remotely, including nine independent triangle computations, 23 mutations, 2040 boost checks, exact LP-dual rows and integer witnesses. Generation diagnostics: on elliptic-point levels `msissymbol` needed the expanded list including the zero elliptic generators (37 has nine, not five); the census was launched with this correction. Stack-growth warnings were distinguished from errors. All probability and universal inputs stay separate from numerical checks. No script invokes a proof assistant.

## 12 — Round 1 adversarial pass and preservation

**H.** Test the three claims separately: a rectangular integral response, a particular global inverse-different witness, a signed fixed-ray condition.

**S.** Strengthened the standalone controls and reran offloaded with optimization enabled: PASS, 26 rejected mutations. The tilted selector pairs with the true level-37 rows as 1048578 and 1048576 and its proposed complement is not T₂-stable. Symbolic checks include both raised and primitive bad Euler coordinates, the S1b quartic identities, Frobenius differential collapse and virtual norm four. All JSON hashes match the original replay. The 222e primitive sign kernel forces height 89 but the independent 8-cusp row reaches 44 at the same 9 labels per cusp.

**M.** The sign bound is not competitive with the best unrelated general modular-degree results; it improves the constructive first-character comparison. No paid-up coefficient height follows from saturation. PET on the whole semistable Frey class is not a weaker replacement for abc. A pointed test cannot replace functional equations on prefix-patched data. The prime-only cancellation at n=12 was explicitly truncated and the complete measured prefix had the opposite cross sign.

**R.** R-SIGN, R-SECTION, R-RAY as stated in the report. Independent review should check content normalization, bad-prime orientation, arithmetic specialization on both charts, and multiplicative phase grouping.

**P.** Preserve all three mechanisms, prioritize the compressed-sector affine problem with a hierarchy of sign subgroups. No persistent computation left running.

# Phase 2 · Round 2 · 12 December 2026

## R2.0 — new inputs and preserved controls

**H.** Keep the Round 1 proofs and replay frozen. Split the search into (i) a binary tree of Walsh restrictions on the actual coefficient order, (ii) the zero/pole transition graph of the iterated quartic correspondence, (iii) finite Euler deletion in the tangent disk. The relevant objects are integral coefficient lattices with sum/difference maps, finite covers with pullback of differentials, and meromorphic germs acted on by Dirichlet convolution.

**S.** Read both new Round 2 frontier reports. The worker census confirms the maximum cup targets at 222, 1110, 1218, 1290, 2130 are e,c,h,h,n. Their cups are 2484, 49280, 120960, 1068480, 1447680. At 1290h the sign dimension is only 14; primitive sign response 66780. At 2130n these are 20 and 90480. At 222e they are 8 and 621. The earlier 1218 one-cusp adaptive bound 2 is not a lower bound.

**M.** A unit covering radius is not an admissible input (52/51 at level 37). A small surplus after dividing by a growing tensor power is not a pointwise norm bound. Central prime flips preserve the even-power and diagonal data but not the global continuation. All three issues need to be visible in the tests.

**R.** Obtain primitive sparse signed rows with explicit total label counts; compute effective all-depth finite and archimedean losses; separate the actual cofactor cross term from the diagonal and from a deterministic relabeling.

**P.** Generate sign rows at smooth indices using the small-prime completed algebra. Keep independent exact response checks. Use the full orbit when counting labels.

## R2.1 — adapt in the integral order, not in an HNF coordinate chart

**H.** Extend the completed sign matrices to small good primes via one cyclic *dual* Manin path. Given columns indexed by smooth labels, whiten the image, pursue the primitive axis greedily and reserve a consecutive low band for the last integer correction. A row on all cusps counts every occupied (cusp,index) separately.

**S.** At 1290h, primes through 33 gave mass 36800 on the 483 largest axes, strictly too little for 66780. Through 397 the mass is 164927; however raw HNF whitening still produced correction height 65. A nominal LP terminal height 0.026 simultaneously required target response 5216 on an implausibly small band. Exact row-basis reduction before whitening removed that numerical pathology. At 2130n the exploratory 397-prime path job exceeded the bounded GP run; reducing the generator limit to 127 suffices at **all five levels**. With limit 127, final counts on the sign slice in order 222e,1110c,1218h,1290h,2130n are 15,20,41,196,151, every height **one**. Each includes a small affine correction. The preliminary implementation also hit and fixed an omitted GP argument and infinite endpoint; these are not negative mathematical evidence.

**M.** These are exact integral responses, not an LP solution; a poor basis can ruin the search, never the equality checked at the end. The 222e symmetric response is twice primitive. The small generator result does not extrapolate to unbounded levels. A single-sign symmetric lift is admissible but is not yet the mixed test.

**R.** For a binary subgroup split solve the integral simultaneous conditions on sums and differences, and quantify how the parity restriction changes the covering radius. For the large targets try all terms on only half of the cusps, counted at full cost.

**P.** Extend to one sibling per level and keep the ternary solutions as a fallback. Use exact bounded witnesses; do not assume a unit kernel radius.

## R2.2 — binary flag and the 222e primitive split

**H.** Project first onto the index-two subgroup where two characters χ, ψ agree. The two remaining cosets carry rows a,b; the surviving sectors see a+b and a−b. An integral inverse requires coordinate parity agreement; the two response equations alone are insufficient. The half-only version has b=0.

**S.** At 222e with χ=4 (least significant bit = smallest prime), the seven short simultaneous sum/difference image divisors for a target sign response 621 against ψ=0,1,2,3,5,6,7 are 1,2,2,1,1,1,2. For ψ=0, a partition of the 15-term signed support (mask 17) gives a primitive mixed ternary row of just 60 cusp labels. A half-only ternary lift uses 16×4. At 1110c,1218h,1290h the half-only ternary solutions have 49,81,576 terms respectively before the 8-point orbit. At 2130n the first half-only solutions have height two and the full orbit height one. An early coordinate reduction assumed all labels below twice the sign prefix were present; it hit omitted bad primes 37,43,71. Restricting the basis reduction to actually generated labels fixed the search, with independent exact response tests.

**M.** The dyadic mixed effect is real, but not necessary for every target: 1290h already has symmetric height one at the primitive response. Exact membership at unrestricted height has not been confused with a claim about an a priori support. Divisors in a short two-sector image need not by themselves be stable under extending the support.

**R.** For a fixed support bound the kernel radius by the binary flag. Inverse Walsh costs are l1 averages of sibling errors. Condition a sector on exact compatibility with already chosen siblings; use projected kernel lattices. At the last leaf one pays the full dyadic factor. Also center compatible approximations by convex interpolation, and use mean-zero bounded rounding to pay a square sum instead of an l1 sum.

**P.** Seek height one on 2130n half-orbit too; then consolidate. Do not discard the exact 222e support partition.

## R2.3 — tower contact polynomials, before experiments

**H.** Write $z_0=A/C$, $S=C-2A$, $z_i=1-u_i^4$, $\phi(u_i)=z_{i-1}$, $T^4=z_n$. The logarithmic differential ratio per step is $1/[u_i(1+u_i^2)]$. Rather than Belyi-postcomposing the entire cover, recursively form $G_0=S$, $G_{j+1}=S^{4d}\prod_{u}G_j(1-u^4,1)$, $d=4^j$, on the two reciprocal roots. This clears each new 1/2 contact back on the original base.

**S.** Symbolic derivation gives $G_1=S^4+32C^2 S^2-32C^4$. The scalar numerator at depth n is $2^n C\prod_{i=0}^{n-2}G_i$ times $T/(1+u_n^2)\prod_{i<n}1/[u_i(1+u_i^2)]$. Use denominator exponents $\lceil k/2^{n+2}\rceil$ on ac, $\lceil k/2^{n+1}\rceil$ on b, $\lceil k/2^{n-1-i}\rceil$ on each $G_i$. At a new mark of local order l, the zero branch costs $-l+l/2^{n-1-i}$; the pole branch costs $-l+2l/2^{n-1-i}$. Other marks on the very same path cannot recur at odd primes. The denominator rounding only needs normalized residual strictly greater than −1, not a maximal local degree claim. Dyadically $v(z_n)=6(1-2^{-n})+v_2(ac)/2^n$.

**M.** The high-degree auxiliary radicals are a new cost. Minkowski controls surplus, not these particular sections. Collisions across *different* paths cannot be handled by blindly assuming coprime resultants. The recursion must prove a mark multiplicity inequality even at collisions.

**R.** Prove exact height and contact cocycles for G, with explicit archimedean constants and an honest account of the new denominator. Explore the S1b reciprocal symmetry as an independent check.

**P.** Test both explicit n=3,4 and a symbolic general recurrence. Seek cancellation of the auxiliary height using the actual real branch factors rather than a generic Belyi degree.

## R2.4 — localize the measured cross term before proposing cancellation

**H.** Partition the n=12, ξ=−1, through-2^20 observation by Ω with multiplicity and largest prime factor. Also distinguish shared largest/smallest prime, apply Euler deletion, and a deterministic central flip in every shell (up to quota, ascending).

**S.** The new verifier recomputed the million-term prefix directly by outward 160-bit integer Horner intervals. Lower endpoints in billionths: total cross 10810219, same largest prime −125035936, same smallest +116508140. Pairs of one semiprime and one 1024-smooth Ω≥3 contribute +205925633. In the saddle shell the only cofactors possible are 1 and 2; their individual energies 408 and 61523 combine with cross 5354. Deleting 2 makes the full cross −116661290, deleting both 2 and 3 gives +283546810. Odd squarefree gives −109802340. Flipping 670 primes starting at 101 gives energy 5530719606 without moving the diagonal 421484286. These are partial observations, not estimates of the full n=12 coefficient. The frozen prime input was copied into the working directory from the sealed data after the first call looked there rather than at the generation shard.

**M.** Negative terms sharing a largest prime are not enough. A positive block between different arithmetic types dominates several negative blocks. Even the sign after Euler deletion is not monotone. An unqualified Möbius multiplication could exchange poles and zeros.

**R.** Remove repeated prime factors *without* introducing denominator zeros on the closed right half of the strip; use the symmetric square at 2s and a short-prime exclusion. Analyze the changed prime law itself, not only the raw arithmetic.

**P.** Prove a rough, squarefree ray test and an all-n lower bound for the central-flip decoy.

## R2.5 — why a sparse central change is fatal on a tangent ray

**H.** On ξ=−1 scale z=5t/9; then s−1=3(1−t)/(3+t). The log Euler change is a positive mixture of kernels exp(−x+4xt/(3+t)) at x=j log p with weights 4/(j p^j). These Taylor coefficients need not be positive individually. The real saddle at x=4n/3 is inside their positive Gaussian range.

**S.** For |t|=r near one the real part of 4t/(3+t) has a unique quadratic maximum at t=r. Its logarithmic speed at 1 is 3/4 with derivative 3/8. A single dyadic prime shell at x=4n/3 supplies at least a constant times exp(−(4n/(3 log 2))^(2/3))/sqrt(n); Cauchy suppresses x outside a fixed multiple of the n^(2/3) saddle window relative to this. Hence eventual positivity and adjacent ratio 1+O(n^(−1/3)) for the log sequence should transfer to the raw observable by convolution.

**M.** A radius-of-convergence proof gives only a root limsup. A limsup would not refute the weaker fixed-ray liminf criterion. Coefficient transfer must not assume positivity of the background Artin sequence or a zero-free disk past s=1.

**R.** Establish convolution long tails and recover the leading constant at the nonzero value L(1) using analyticity on a neighborhood of the closed *scaled* disk.

**P.** Keep the full proof with the 1+ν Booker calibration. Distinguish adding −1 as diagnostic from denominator-angle membership.

## R2.6 — no merging in the backward tree, and a reversible norm formula

**H.** Use S=C−2A and the G tower of R2.3. Each child y has four predecessors u^4=1−y followed by φ. Above 2 a mark y of order −1 gives u of order −1/4, whence 1/2−u/(1+u²) again has order −1. Identification by u↔1/u would replace y by y/(y−1), which is a 2-adic unit. Thus no collisions at any depth in characteristic zero, nor across generations. In particular G_j has no negative real root: such an input gives two conjugate first choices, hence a collision. This gives an effective positive lower bound for every intermediate normalized mark on the compact real starting interval, even at higher depth.

**S.** The first degrees are 1,4,16,64. G₂(−a,b) has positive coefficients and is odd at odd b. For 48384+15625 the depth-four new factor has 337 exactly squared. The odd valuation identity is stronger than generic smooth reduction: log|G_{i+1}| is the *sum* over reciprocal children evaluated at locally primitive coordinates. The scales at the pole child cancel the resultant leading factor. Thus k≥l at every encountered mark, even at collisions. Archimedean H=max(1,|z|,|1−z|), M=|1−2z|/H, Q=|z(1−z)|/H⁴. For D=max(2|1+u²|,|1±u|²), H'=H(1−u⁴), one has |z'|/H'=(D²/H')√Q, 1≤D²/H'≤16. The weighted log derivative per step has size (16 H'/D²)/M after height telescoping. The terminal factor is comparable to (|z_n|/H_n)^{1/4}. The final loss is exactly Q₀^{1/2^{n+2}} up to effective depth constants.

**M.** With Δ_j=∏p^ceil(k/2^{n−1−j}) the auxiliary factors |G_j|/Δ_j are ≥1. Ignoring them on the *upper* side would be wrong. The reverse lower bound survives unconditionally. For a new PET upper bound choose a Belyi postcomposition marking every root; its extra fibres pay their own archimedean aspect through an actual small complementary binary factor.

**R.** Bound the residual product of power parts times the original radical defect. At depth two this includes the old mixed height and credit; at higher depth it is a family of explicit forms of rapidly growing degrees, not a Minkowski surplus argument.

**P.** Record effective constants via the minimum of univariate polynomials or discriminant-free recursion. Audit the odd collision and dyadic branches independently in the verifier.

## R2.7 — exact sibling-only congestion repair

**H.** Start from a half-orbit solution x with both target and opposing equations satisfied. Replace (x,0) by (x−w,w), where w belongs only to the opposing kernel. This is a true fractional-centre rounding problem at x/2, not another full-system integer inversion.

**S.** At 2130n, varying the reserve produced one overfull coefficient at label 24 among 369. Neither the first 18 elementary column-trade batches nor four time/node-bounded MILP trials yielded a half-only ternary lift. In the opposing sector only, the 115-band supplies a 33-term ternary compensation for the single required unit at 24. The resulting coset supports are 402 and 34; every coefficient is ternary, at 3488 total cusp labels. The unrestricted optimum is therefore one. The exact primitive mixed lifts at 222e and 2130n use different mechanisms. Earlier two-move searches in joint low-band kernels also cut 2 terms in one coset at 1290h and 1218h, not needed for the stated minima.

**M.** A height-two half-orbit certificate does not refute height one there. At 2130n the full symmetric orbit was already sufficient at height one. The significance is the exact repair holding the χ profile fixed, even at a local overload.

**R.** Control the opposing kernel radii along a flag, or just these specified inhomogeneous centres. Worst-case coverage is sufficient, not necessary.

**P.** Consolidate the measured rows. Replay by reconstructing matrix projectors on each side from dual cyclic paths, independently of the HNF and optimizer coordinates.

## R2.8 — depth constants and the squarefree analytic repair

**H.** Bound each G on the negative real interval by homogeneous dyadic subdivision and polarize the resulting inequalities along a chosen branch. On the ray keep odd squarefree terms only, with the option of deleting primes through log² n. Use a positive power n^δ below the random RMS threshold to compensate local-product shrinkage.

**S.** The depth-five G₃ has a negative coefficient after A↦−A (minimum −8480141266984040256679487910010539118453258715136), refuting coefficientwise positivity. A unit-step projective subdivision to depth 20 was insufficient; genuine dyadic halves certify positivity on the whole real interval. Direct real-root count gave the same verdict. The exact ledger uses the uniform ceil denominator, with an optional extra dyadic power by the dyadic order. At 53 and 107 the S1b cubic obstruction is 3. Three large degree-16 values have incomplete factorization; no primality or squarefreeness assigned to the residuals. The 350 additional half-only 2130n searches did not close the single-overload task. The two-coset primitive solution does not depend on them.

**M.** The squarefree ratio is holomorphic and nonvanishing locally on the closed right half because the second-order term is minus Sym² and the rest is absolutely summable. Prime 2 must be treated separately: one trace has magnitude larger than √2. This step uses only Brauer/Hecke nonvanishing at Re=1 for the adjoint, not full doublet holomorphy.

**R.** Beat n^(−2δ) in the liminf for the deterministic squared signed test. Geometrically, bound the explicit excess product over the squarefree branch form. Modularly, pass from the tested centres to uniform sparse lift bounds.

**P.** Freeze the finite certificates, complete proofs and adversarial replay. Keep the entire power loss visible.

## R2.9 — late discovery: saturation is a maximum over branches, not a sum of deficits

**H.** Pass from (7) to the exact rational scalar of the differential numerator at every power. Retain all branches by proving full specialization degree first. For $z_i=1-u_i^4$, its quadratic norm equals $-64z_{i-1}(1-z_{i-1})/(1-2z_{i-1})^4$. A nonsquare ac starts an induction excluding both signs as squares. For ac square use the first-field square-area obstruction, then the same induction. Thus every step and the final quartic have full degree, including the cases not covered by a single odd valuation.

**S.** For a mark of order l priced by d the zero child has minimal corrected order plus different $K-l+1+(l-\gcd(l,d))/d$, K the sum of all contact orders at p. The pole child costs no more. Thus the true defect is a **maximum** of $l-1-(l-\gcd(l,d))/d$. At $m=2^{n+1}$ all odd fractions are integral after scaling. At 2 for odd $k=v_2(ac)$ every radical has odd pre-extraction order in its current field, giving normalized different $n+3-1/2^{n+2}$ exactly. At depth four the product G₀G₁G₂ has odd discriminant factors $3^{20}7^8 17^8 337^{12}2129^8$. Ten rational multiple residual roots occur at the last two primes. The low control $-48384/15625$ reduces to −155 modulo 337, a double root of G₂ with total order two: two separate first-order contacts, so the saturated denominator is $337^2$, not 337. This **removes** the tentative 337 penalty in R2.6 on the saturated line, without changing the safe (7) ledger.

**M.** The safe W loses at collisions, even at odd tame primes. Over a larger ambient field extra ramification may improve denominators; exactness is asserted in the given coordinate field only. The first discriminant pilot accidentally treated the sign −1 as a modulus. Adding the sharp test initially left an early main call; the integrated pass moves the call after all definitions. The separate uniformizer pilot needed an unshadowed polynomial variable.

**R.** Charge only the largest one-branch defect in the field comparison. Study whether it can be dominated jointly with the original squarefree defect. This is still a global point-height problem.

**P.** Promote the collision and dyadic rules to the main theorem, not a footnote. Keep both the uniform witness and the exact line normalization.

## R2.10 — stronger decoy transfer, decisive local replay and handoff

**H.** Prove the moving rough squarefree filter still detects all late central flips, not just the original observable. Check wild exponents via an independent local generator: a Bézout power of the fourth-root coordinate is an Eisenstein uniformizer when k is odd.

**S.** Cutting convolutions at log³ n separates a unique large summand from a superpolynomially small middle. On the scaled disk the sieve multiplier extends an additional constant/log Y and costs only powers of log Y, so it transports the full-index log law. The independently built local polynomials through degree 64 give power-one exponents 7,7,7,8 for the matched high input and 6,7,7,8 for the anti-dyadic one. The final optimized standalone replay passed: 30 rejected mutations, both relevant endomorphisms at each level, 13,056 floor checks, 4,095 collision parity checks, the exact prefix reaccumulation. Separate uniformizer replay rejected its wrong-wild-bit mutation. The frozen artifacts retain their original ordinary hashes.

**M.** The anti-dyadic conductor comparison, the two-point shift, tilted complement, characteristic-p, virtual, central-flip and patched-prefix controls do not prove the global estimates. The cofactor prefix is not the full order-12 observable. The least saturated rational-line vector need not be an unrestricted shortest vector. Positive search certificates do not control universal covering radii.

**R.** Focus next on (10b) with one maximal branch defect, on sparse terminal radii in (5), and on deterministic rough squarefree cofactor decorrelation (17). No universal anchor closed.

**P.** Round 2 packaged. Prefer a fresh independent proof check of B3′ and B8 over repetition of the finite pilots. Worker resumption shards retained. No unattended work required.

## R3.0 — outcome / constraints / verification loop opened

**H (outcome).** Three falsifiable tests: does the negative-coordinate contact rule gain again over the post-power eighth line? Can one round every dyadically eligible lift over a small sign core, then find primitive ternary rows beyond 2130? Does balancing remove the signed doublet obstruction, or only the auxiliary odd symmetric powers?

**S (constraints).** Read the transfer, fibres, support and split-orientation notes; the small-core and balanced-decoy study; the two-prime discrepancy study; and the Adams and covolume arguments. Distinguish negative and split parameters, actual and virtual doublets, primitive and multiple responses, and the calibrated ray versus the finite prefix. Only the designated worker runs searches and replays. Reports and replay programs of both earlier rounds remain frozen.

**M (verification).** A terminal-field comparison alone does not preserve a prescribed line. A decrease of the moving filter's first-prime count is not a cofactor bound. A primitive sign certificate can become imprimitive after Walsh averaging. Check all three before promoting any result.

**R.** Isolate the genuinely moving prime loss; replace wide adjacent norms by orthogonal conditional errors; determine the two opposite spin responses under balancing.

**P.** Use exact residue tests, independent symbol reconstruction, and a new extended signed prefix. Keep Gate C at 0/6.

## R3.1 — pilot: hard levels and exceptional residues

**H (outcome).** Require response exactly m on all cusp labels, height one, total count at most the specified cap. Try the previous pursuit without extending the prime matrices at all. Test whether depth-four internal coincidences are even accessible with a sixteenth power denominator.

**S (constraints / verification).** The worker's elldata and absolute cups give 2730k, 2310o, 3570m and 3570b. Signs give slice responses 13440, 1440, 900, 6720 and T=32. Search using just primes up to sign Sturm found 66, 38, 33, 65 signed indices, respectively, all ternary. A rational 2-torsion root query initially used a missing function; factoring the cubic gives the full split models explicitly. Prime data for the 41959 lift extended in seven disjoint worker shards through 2^23. At the negative sixteenth-power parameter only the shared −1 at 337 is accessible among multiple roots. At the negative seventh-power parameter only the internal 212 at 2129 is accessible.

**M.** The sign successes here involve no nontrivial dyadic repair; they cannot test a worst-case full lattice by themselves. 3570b is an additional rational elliptic control, not labelled Frey. A measurement of all powers at fixed exceptional primes must not imply an uncontrolled prime has multiplicity one.

**R.** Prove a joint bound for fixed-prime losses including the original radical with an explicit remaining moving budget, and an actual whole-kernel bound on these sign supports.

**P.** Retain all four pilots pending exact replay. Separate the post-power and collision savings prime by prime.

## R3.2 — charging fixed primes jointly, rather than discarding collisions

**H (outcome).** Keep the archimedean pair a,b in the p-adic subspace theorem. At each fixed prime charge the largest contact of the squarefree homogeneous product. The simultaneous S part should cost at most $ab c^{o(1)}$, irrespective of how many factors meet modulo a small prime.

**S (constraints / verification).** Distinct projective factors have bounded common valuation on primitive pairs. Choose a closest algebraic linear factor and a transverse unit locally. The two-form product is then bounded above by a fixed multiple of the reciprocal S part. With the infinite pair, the subspace theorem leaves only finitely many primitive exceptions. Off-S repeated charges are $p^{l-1-(l-\gcd(l,d))/d}$. Price all fixed primes at $1-1/D$ per order, including 2. Cancelling the exact baseline gives $c^{-3/D} b^{1/D}$ times off-S losses up to subpower. On $(1,2^k-1,2^k)$ the dyadic cost saturates the weakest exponent after dividing off the moving factor.

**M.** This does not allow S to grow. A fixed p is not uniformly negligible on its own: one needs the charge jointly with the original radical. Rational split coordinates require a different base. For $B=r^8$ the product $(r^{16}+16)(r^{16}-16)$ is squarefree as a polynomial; its fixed-prime part is at most $r^{1+o(1)}$. This leaves explicit latitude for mobile loss on the two-branch minimum.

**R.** Prove an independent moving-prime inequality with this latitude, or partition by the largest prime with a repeated contact. Test the two-branch ratio and confirm where the strict eighth-power gain already exhausts the old line.

**P.** Pursue a large-square divisor isolation on integer parameters.

## R3.3 — amplification by deliberately asymmetric local deletion

**H (outcome).** Replace the log-squared cutoff in the genuine critical test by $Y$ nearly quadratic in n. A plain deletion need not have an inverse of polynomial size. Instead append a trace-selective collar, fixed without knowing any pole or coefficient sign sum.

**S (constraints / verification).** Both degree-two traces equal +1 and −1 on two positive-density classes. The ordinary truncated first moment is little-oh of $\sqrt Y/\log Y$ by fixed-field prime density. In a collar $Y<p\le hY$ the selected moment is proportional to $\Re(Y^{-it}(h^{1/2-it}-1)/(1/2-it))$. For h=2,4 these two complex directions span unless $t\log 2$ is a multiple of π. Add 3,9 to avoid that resonance, and allow either class. At t=0 a single negative collar works. For $Y\asymp n^2/\log^2 n$, logarithmic derivatives at a boundary pole cost $o(n^j)$ and the outer contour moves by $1/\log n$.

**M.** A single dyadic collar has a genuine resonance. The multiplier is not fixed, and the selected prime labels must be taken before testing the signed coefficients. The balanced relabeling flips neither trace-one class but forces opposite first-power contributions in the two doublets. Its analytic product can therefore miss a large signed signal.

**R.** Establish the eight-filter dichotomy and carry it through a deterministic full-index comparison; check whether Fourier recovery for the two-prime test survives deleting the very modulus being measured.

**P.** Replace chasing a trend in the raw cross term by explicit sign changes and ray-dependent exclusion tests. Keep the finite prefix separate from the asymptotic proof.

## R3.4 — the dyadic saving was not a rounding bit

**H (outcome).** Initially predicted successive unit-Kummer differents of one for all ramified first steps at k=4. Test the square class before claiming exactness.

**S (constraints / verification).** At $a=16$, $b$ odd, $\theta^2=-c$, the first two radicals are $\theta,\sqrt{-2b\theta}$. At $b\equiv1\bmod4$ put $\pi=1+\theta$ and $U=-2b\theta/\pi^2$. If $b\equiv1\bmod8$, then $U/\theta^2\equiv1\pmod4$, so step two is unramified or split. At $b\equiv5\bmod8$, the order of $U-1$ in the quadratic field is three. Normalized increments are 1, 1/2, then 1 thereafter. Direct 2-maximal discriminants at depth two for every odd b through 79 gave 54,62,56,62 by b modulo eight. Forward eliminants through depth three give the twelve values in `branches_r3.json`.

**M.** The initial all-ramified prediction missed cancellation in $2/\pi^2$. A depth-four direct discriminant pilot overflowed its initial GP stack. The receipt uses degrees 8,16,32, not a claim of an independent degree-64 integral-basis calculation. The paper induction continues. At depth two the published eighth witness spent *none* of the wild different. It can be divided by exactly $2^{27},2^{28},2^{31}$ according to case, with no second copy of the odd-prime saving.

**R.** After fixed-prime elimination only moving repeated factors remain. On the positive split orientation the exact minimum is already saturated at two; the negative-coordinate saving cannot be imposed there.

**P.** Establish and tabulate the exact k=4 induction. Use a square-divisor window to isolate a large-prime bottleneck for the split eighth powers.

## R3.5 — real sign geometry, an imprimitive control and the finite rays

**H (outcome).** Merge the adjacent right inverses with leverage deletion. Test a genuinely dyadic class as well as the requested levels. Assess the true moving rough cutoff, not odd-squarefree alone.

**S (constraints / verification).** At 2534e, the sign primitive produces $2m$. Siblings 2534a and 2534i were parity eligible on the sign prefix; 2534b and 2534h were not. A joint pursuit at 2534a and low-band solve gave a 178-term height-two vector, 712 cusp labels at m. The exact sign-core calculation at 2730k removes 19 columns from 99, all leverages below 0.238, terminal orthogonal row energy below 69.409. First GP core pilot used a reserved function name; renamed it before replay. Sampled rays at orders 12–14 through $2^{23}$ all had positive cross at the actual log-squared cutoff. At order 14 the higher cutoff gives a negative cross, changing back to positive for every negative trace-one collar. The paired finite decoy used 4,522 disjoint pairs. It preserves the diagonal but has an enormous positive cross.

**M.** Finite pairing does not implement the asymptotic progression staircase. No claim that ternary fails at 2534. The nontrivial correction at 2534e is not needed at 2730k. Repeated-cutoff recovery of additive twists loses the q-divisible terms unless explicitly restored.

**R.** Replace a whole support estimate by terminal Gram–Schmidt row energy or projected volumes. For twists, restore the small Euler factors *inside* the analytic coefficient extractor, before comparing either orientation.

**P.** Include independent full matrix and extended prime replay, mutation tests and precise signed conditions. Retain both raw and rough statements.

## R3.6 — adversarial reversal, and the stronger collar scale

**H (outcome).** Try to promote the eight-filter signal from $n/\log^2 n$ to $n/\log n$ in the logarithm without a simplicity assumption. Verify the odd-character signs without assuming the printed group labels.

**S (constraints / verification).** In the formal algebra $t^2=t+1$, the Chebyshev replay contradicted the inherited sentence on the order-five pair. For $x=-t,y=1-t$, the fifth traces are +2 and −2. It is $g_x,-g_y$ that have order five. The full period replay still cancels odd changes of Sym³, Sym⁵, Adams fifth and the two-trace sum. In the analytic test take $Y=\lfloor(\kappa_\xi n)^2\rfloor$ with a small prescribed constant. On a $1/(C_\xi\log n)$ enlargement, $\log M$ costs $O(\kappa_\xi n/\log n)$. Keep its first derivative inside the top binomial coefficient; the leading factor becomes $(1+\partial_u\log M/n)^{h-1}$ and stays separated from zero. Higher log derivatives cost $o(n^j)$.

**M.** Treating the first derivative as little-oh at the quadratic cutoff is unjustified. A single collar misses possible phases. The two pairs of incommensurable scales avoid that defect. The finite higher-cutoff table tests the slower schedule, not the small-constant asymptotic scale. The finite countermodel is not a new Galois representation.

**R.** Bound positive signed energy by a subexponential of scale $n/\log n$ on common subsequences of eight entirely prescribed filters. At right-hand candidates beyond 13/15 a different, affine disk lets one remove primes through $n^{15/2}$ and restore the required unit and nonunit Fourier pieces by causal inversion.

**P.** Write the stronger theorem with its contour budget and explain the exact reach of executable checks. The mutation pilot rejects 40 perturbations; keep the integrated pass separate.

## R3.7 — close the loop: what is tested and what is not

**H (outcome).** Demand an exact check of the displayed selectors, local exponents and measured energies, plus negative controls of all three different kinds. Preserve earlier seals.

**S (constraints / verification).** The integrated worker replay passed under optimization, rejecting 40 mutations. Independent smaller formal models passed five more negative controls including an injected leading quadratic curvature and a missing nonunit Fourier term. All four ternary and the one height-two primitive actions were replayed; the 2730k sign radius bound is 13.7410 on the tested support, not a consequence of height one alone. Fresh extension labels number 482,138. The 94 odd-prime and 50 split tests and the twelve dyadic integral discriminants were reproduced. The scoped wiki validator accepted six sources, report and index links, all eight fields and both normalized document seals. Frozen report and verifier digests agree with the handoff.

**M.** The executable adversaries include changed receipts compared with recomputed data, not independent proofs of every general lemma. The degree-64 maximal-order pilot was not used. The arithmetic bound (1) is an application of the existing binary-form S-part theorem with the actual contact weights, not a new Subspace Theorem. Neither an amplified criterion nor the fixed-pair extractor proves signed cancellation. No claim that large square divisors are rare follows from (6) without additional work.

**R.** Test the new common-subsequence upper bound (10), then the mobile square contributions in (5)–(6) and terminal quotient volumes in (9). Independent proof audit is needed before promoting any of these to an archive implication.

**P.** Round 3 handed back as local research artifacts only. No universal anchor closed and no further worker job required.

## R4.1 — which cross terms can possibly be small?

**H (outcome).** Replace the positive cross in R3 (10) by separate estimates on the even and odd numbers of rough prime factors. Compare with the *split* cusp transform, not the raw L-function energy. Search actual levels larger than 3570 and isolate a terminal obstruction that survives affine core deletion.

**S (constraints / verification).** Frobenius regeneration started from the supplied oriented determinant chart; the full grid-check import requires an unavailable arithmetic module, so only its GP chart and shard definitions were used. The independent degree-24 frozen prefix will be used for comparison. An elliptic database screen found model 4290u2 with root gaps 255879,121 and 3990g2 with gaps 19,6125. Signed action searches on the two levels started, one at a time. All new computation uses the assigned worker at reduced priority and with two OpenMP threads.

**M.** Parity is not innocent. On squarefree m, weighting by the parity sign changes the Euler product to the inverse L times a quadratic correction with leading term **minus one**, not the adjoint. Thus nonreal zeros can amplify parity while the true two-channel sum is negligible. At the centre the inverse zeta correction can cancel a simple zero; this case must not be used as a shortcut.

**R.** Prove a dichotomy using noncentral zeros or genuine poles, and quantify the required between-parity cancellation by a signed angle or relative-deficit inequality. Bind it to split-cusp coefficients by an exact finite causal identity.

**P.** Retain parity as a diagnostic **of** cancellation; compute it for every collar and cut. Keep original cofactor classes separately.

## R4.2 — use three colours, not two

**H (outcome).** Force an obstruction on the original minus-one ray itself, with no extra angle set for zeros. Put $z=\exp(2\pi i/3)$ and mark each rough m by $z^{\Omega(m)}$. Then the second Euler term gives $L^z\zeta(2s)^{(z-z^2)/2}L(2s,\mathrm{Ad})^{-(z+z^2)/2}$ up to analytic units. At a signed central order v the net exponent is $-v/2+i\sqrt3(v-1)/2$. Unlike the parity exponent this is singular even at a simple central zero.

**S (constraints / verification).** The 86 million oriented extension agrees with the supplied concatenation digest. A first integer aggregation used four bins (1,2,odd larger,even larger); those bins cannot resolve three colours. A second pass therefore uses exact factor counts one through seven, on the original base, slower collars and the actual small-constant collars. The grouped integer centres will be compared where both passes overlap. Search proposed height-one rows with 117 indices on 4290u and 60 on 3990g. Separate absolute cups: 1161216 and 26880, respectively 32 times the sign responses 36288 and 840.

**M.** The centre alone is not enough: nearer genuine zeros need not be excluded. On a fixed preimage circle, nearest zeros or poles with smallest real part form at most one conjugate pair. The moving collar with common trace sign and incommensurable apertures can break their tie since the colouring is not real. This avoids an invalid single-singularity assumption or a claim about the angular distribution of genuine zeros.

**R.** Prove moving Hankel transfer at the central branch point and at every nearest interior branch point. Test how adding smoother intermediate labels changes the terminal radius while preserving both actual selectors.

**P.** Push the three-colour obstruction and use two independent radius alphabets. The intended contradiction is to *separately* small colour energies, not to the unchanged signed target.

## R4.3 — a narrow split-cusp window, and a small perturbation

**H (outcome).** Detect any surviving pole from only one angle-free block of actual split-cusp coefficients. Try to break stable versions of signed cancellation, not merely its absolute-value analogue.

**S (constraints / verification).** Conditional on no interior poles, normalizing the entire induced numerator and denominator on local disks about $2+it$ costs powers of $2+|t|$. Remove Blaschke zeros before taking their quotient. On $|w|=1-1/n$ this loses at most $(2+|t|)^{A\log n}$, with **no gamma cost for large positive real s** because the cusp has been split. At a finite boundary point $w_*$ use a probability polynomial in $w/w_*$ with zero at 1, positive constant and linear terms. Raising to a large fixed multiple of $\log n$ kills both the tail near 1 and the complementary arc without enlarging the coefficient 1-norm. The pole contributes coherently on every late translate. At a genuine zero of the unmarked L, the first two derivatives in the multiplicative factor marker have distinct phases; for a nonreal tied pair the ratio of the two aperture vectors is neither real nor purely imaginary in the minus-one disk.

**M.** A polynomial merely peaking at the desired angle without zero at 1 would have paid an extra log-log in this argument. A parity or cubic colouring need not reflect the actual smallness of the sum. The single real phase derivative can also cancel against its conjugate, so retain the second derivative. Uniform decay of *all* tiny completely multiplicative deformations is a stronger and vulnerable claim.

**R.** Show short-block mean-square smallness for the genuine split cusp without postulating its full Dirichlet energy. Test the two-derivative and near-unit finite-difference statements against local transfer and exact DFT identities.

**P.** Formalize as necessary instability of a proof by robustness. The signed target itself is not contradicted.

## R4.4 — wider stepping stones and genuine cofactor reversals

**H (outcome).** Add actual smooth intermediate indices, 40 available ranks per dyadic shell, rather than gamble that every last wide column has a cheap projection onto the tiny old support. Preserve the same nonzero rows.

**S (constraints / verification).** At 2730k the naked increasing order can incur an insertion squared norm above 719 in floating exploration; the 40-step prescription certifies a maximum below 4.279. Exact raw-symbol and determinant checks give whole-slice radius bounds 4.14424, 4.90194, 5.82767 at 2730k, 3990g, 4290u on 569, 569, 666 indices. At order 14 the base signed cross drops from 67448690 to −604838 billionths between the old cutoff and 86 million; at order 20 all three ordinary cofactor interactions are negative at 86 million. Full moment replay covers 5670 bins and agrees with all 30 frozen overlap sets. One R3 table entry used the upper rather than lower endpoint for the order-14 prime versus three-or-more interaction; the frozen interval itself is correct.

**M.** This is a new alphabet, not proof that the old 2730 radius was exactly 13.741. The 86 million coefficient prefix is much shorter than the theoretical cutoff. Oldform indices are not interchangeable with primitive pairing responses.

**R.** Bound terminal prefix energy or its projected volumes and construct well-conditioned actual ladders uniformly. On the signed side control the complete series, not these prefixes.

**P.** Add an example hiding a large character despite small singleton projections, and compare the exact projected index to both oldform lattices.

## R4.5 — a derivative wall for moving square divisors

**H (outcome).** Force an unbounded moving eighth-power chunk while neutralizing tensor-order savings. Put $f=x^{16}+16$, $q=f/16$, and $R_k=x\sum_{j<k}\binom{-1/16}j(-q)^j$. Then $R_k'=C_k q^{k-1}$ exactly. Evaluate at $x=2^{4(k-1)+v_2((k-1)!)}u$ for odd u. This removes powers of two from R, not from the positive branch's different.

**S (constraints / verification).** For k=8, degree 113 and x of order 32 at two. Every odd prime in q has its entire order multiplied by 8 in $f(R)$ except possibly primes dividing a fixed binomial constant. Exclude those primes by congruences on u. Then the forced mobile loss is $q^7\asymp c^{7/113}$, while the power-one to fourth-power odd gain on this chunk is exactly one. With k=7 a forced seventh power and a varying composite base are not a prime-order-seven assertion; retain this qualification.

**M.** A root of multiplicity k in the composition needs multiplicity k−1 in the derivative. Thus no fixed characteristic-zero polynomial reparametrization can force more than degree minus one of total formal weighted loss, including both other signs. This is a bound on polynomial factors, not on accidental square divisors of values. Saturating the separate fixed-prime exponent is possible with lifts at 17 of order divisible by eight. Their simultaneous saturation with an independent mobile loss is not proved.

**R.** Look for genuinely arithmetic extra multiplicities, or a height-saving estimate conditional on the fixed contact. A single fixed worst-case tax cannot be relaxed by tensor reordering.

**P.** Check the integer parametrization and its exact lower bound, give a joint fixed-contact budget using arbitrary finite rational shifts, and identify what cannot be recovered by polynomial families alone.

## R4.6 — force a second prime without losing the first, and audit transfer constants

**H (outcome).** The cofactor $G_8$ of the eighth lift has simple roots disjoint from q. Use one of its own unbounded primes l to force exact order seven or eight. Test whether a single genuine unit-modulus deformation can already break robustness.

**S (constraints / verification).** The polynomial derivative is $113a_7 q^7 A_8^{15}$ for $q^8G_8$. An initial expanded symbolic-power pilot was stopped and replaced by direct polynomial-ring multiplication, with the same identities through k=12. The exact two-contact witnesses use l = 241, 257, 353, 977, 1153 at each order, verifying $q^8l^e\parallel c$ in the sense of coprime remaining quotient. The 8,8 price is $c^{903/14464}$; 8,7 gives $c^{451/7232}$ with simultaneous positive tensor separation. A real two-derivative test becomes one complex measurement at $(1+i\epsilon)/(1-i\epsilon)$ because its Taylor observation determinant is $4\epsilon^3/(1+\epsilon^2)^2$.

**M.** The conditional phase result uses the assumed entirety only to prove an obstruction to robustness. At the boundary disk it would be incorrect to drop possible additional tied zeros away from its tangency point. They have larger real part, so the centre dominates only after choosing the appropriate collar. The mixed-volume proof must use the tail lattice *projection* and the mixed exterior term; the row parallelepiped does not generally factor as an equality.

**R.** Bound the actual split-cusp block mean, retaining the exact carrier phase. On the modular side test the terminal prefix quotient volumes on the protected sign image; in geometry seek moving losses beyond the forced common chunk rather than adding saved wild powers.

**P.** Include all tied singularities, pure-phase controls, split union-bound radii, and a scoped document seal.

## R4.7 — integration and handback

**H (outcome).** Keep the unmarked analytic target separate from its unstable perturbations, the protected ladder separate from all modular slices, and the polynomial contacts separate from an arithmetic upper bound.

**S (constraints / verification).** Integrated replay with the unit-phase and simultaneous-contact controls rejects 72 mutations. The two-group union bound certifies radii 3.908, 4.378 and 4.852. All six R1–3 report/verifier digests match the frozen handoff. The initial virtual validation tree joined an absolute source name instead of its file name, leaving the report unavailable in that tree; repairing that staging path made all six source links, scoped Markdown, YAML fields and both normalized seals pass. No publication step.

**M.** The contact obstruction gives exponent 903/904 in r, not the needed upper bound 9/8. The interval table is partial; the signed sums beyond the cutoff remain uncontrolled. The 72 tests include receipt mutations, not 72 proofs. The report and inbox use the same normalized internal document hashes; ordinary byte hashes are separate.

**R.** Find one sequence of short quiet blocks for the genuine split cusp. Do not replace the missing cancellation by phase stability or colour-by-colour smallness.

**P.** Ready for independent review; no further computation running. Gate C 0/6.

## R5.1 — two prices on the same prime starts

**H (outcome).** Separate C,F losses from G in the degree-64 three-isogeny construction. Use the degree-eight identities $1+4p^4(p^4-1)=F_+^2$ and $F_-^2+4(p^4-1)=p^8$. Price both via primitive selectors, not by an assumed abc inequality on unrelated triples.

**S (constraints / verification).** The worker factored all ten odd primes 3 through 31, both signs, comparing global reductions of four curves per input and an independent Vélu quotient. The reciprocal minus norm is a **signed polynomial** before taking an absolute value; the initial sign in that resultant test failed and was corrected. G,H have no repeated prime on these inputs; at 13 plus the factor F alone loses 239. The degree-8 and degree-64 discriminants and exact conductor radicals agree.

**M.** New threshold conditional on **two** marked families: $x=\log_p R(C)R(F)$ (logarithm of the product), $y=\log_p R(G)$ give $x+y/4\le 1+22\eta/(1+\eta)+o(1)$, rather than $1+64\eta/(1+\eta)$. No conductor control from the auxiliary Tate model alone.

**R.** Price the partial two-term weighted combination, not a uniform height bound across all elliptic forms.

**P.** Keep the old single-family contract separate and test actual image-to-section flags.

## R5.2 — an actual small-order cusp calculation

**H (outcome).** Compute both split jets and the signed binomial transform using an exponential of the logarithmic Euler polynomial, not by treating a finite time window as full Laguerre coefficients.

**S (constraints / verification).** Reused the authenticated prime ledger. Computed exact prime-linear moments through degree 45, added known prime powers through the cutoff, then translated the positive missing zeta-log exponential by the log cutoff. Ball arithmetic for the complementary half integral and the translated coefficients gives signed intervals for the two embeddings and the virtual Adams function. At order six the first split coefficient is negative, the virtual one positive. The native moment digest starts `9fb21f90`. No Fricke identity in this calculation.

**M.** At higher orders the absolute Euler remainder quickly overwhelms the signal. The finite test does not remove the congruent virtual counterexample. Thin cubing has smooth but not analytic boundary data at the central point.

**R.** Test the central binomial transform at its natural stretched-exponential scale and the original short-block condition separately.

**P.** Keep the calculation, seek rigorous angular localization and a fixed-scale geometric obstruction.

## R5.3 — pivot, exact section and a second polynomial contact

**H (outcome).** On each real coefficient matrix compute two different tests: restrict to the pivot plus two labels and integrate its genuine polygon; on the whole support delete the least-leverage coordinates. For the moving family apply polynomial Hensel interpolation at the *simple cofactor*, not by composing the eighth lift with itself.

**S (constraints / verification).** The pivot array in the first GP attempt was a small-vector type; explicit ordinary-vector conversion fixes indexing. Exact masked flags and both full-coordinate lifts finished at six levels. Matched level 53130 admits the two-row calculation (not all rows): on the cusp rectangle the two image indices are 2 with widths 293504 and 282240. First generic polynomial-interpolation steps in the compressed variable produced degrees 113, 226, 339, unexpectedly below the degree allowance $105(j+1)-1$.

**M.** The source of the degree drop is $R'=c_0 q^7$. With $f(R)/16=q^8g$ and $T=t+qU$, the coefficients $L_i=q^{i-8}R^{(i)}/i!$ are polynomials of degree $15(i-1)$ for $1\le i\le7$ and $L_1=c_0$ constant. Invert $\sum L_i U^i$ against $R\sum_{j=1}^7 a_j q^{8(j-1)} z^j$ modulo $z^8$, specialize $z=g$. Then $q(T)^8 g(t)^8$ divides $f(R(T))/16$ by coprimality, with $\deg T\le12657$. This is better than one additional bounded-budget digit lift. Exact local denominator and leading-degree checks pending.

**R.** Can the derivative remainder of this second interpolation also be priced or removed without repeating old multiplicities?

**P.** Replace large modular interpolation with the shorter divided Taylor recurrence and verify its integer specialization directly.

## R5.4 — divided Taylor replay, fixed-source boundary and the third prime

**H (outcome).** Check whether the second lift gives more than the single-digit R4 method, and whether its degree deficit comes from a further unpriced target component.

**S (constraints / verification).** The first inversion via large quotient rings gave compressed degrees 113,226,339,452 through four steps. I retained those states and switched to the divided Taylor recurrence. A literal variable substitution in the first parity check overflowed the arithmetic stack. Pricing each nonzero exponent $1+16j$ by its coefficient valuation instead yields exact slope −32, next valuation margin 508, degree 12657. In the derivative outside the two known components the residual degree is 896 and its gcd with the pullback of the full target is one modulo 1000000007 with leading degree retained. The polynomial piece alone forces exponent $29778/476747$ in c. One more separate order-eight prime on the now-certified simple cofactor gives $11434759/183070848$.

**M.** The residual derivative contributes no further target ramification. A fixed map with infinitely many integral values has at most two poles on a rational source. Its weighted formal loss cannot exceed one r-power, even allowing an entire source-height repeat budget in the polynomial case. Integer specializations need not obey such a budget. The quartic ideal records one contact, not four.

**R.** Bound the excess on the actually simple pullback factors, or construct a family whose source repeat quotient exceeds the explicit threshold in (8).

**P.** Preserve the improvement and state the fixed-source wall with its arithmetic remainder visible.

## R5.5 — cubic compression and the five marked points

**H (outcome).** Send the four points $0,1,\infty,-8$ in $A/B$ to cubic fibers. Test minimality after the additional quadratic change into the normalized square coordinate.

**S (constraints / verification).** The cross-ratio search found $2(z-1)/(z+2)$ and $3z/(z-4)$ among the permutations of the cubic preimages. Expansion gives the two cubes of (1), with 40 further exact conductor checks. A first two-clean-fiber enumeration found no degree below six, but omitted the possible two extra points in different fibers at degree five. The completed rational elimination checks 448 assignments of that type and 56 surviving rational candidates, all excluded.

**M.** The exponent 5/1403 of R5.1 is superseded **if** the large-price premise is moved to one of the smaller curves. A single degree-48 premise gives 5/3067; combining it with degree 8 gives 5/1147. Minimality holds in u, not on all covers. A nontrivial repeat 361 at the minus-23 end factor is a saving, not common content of the triple.

**R.** Prove the weighted pair of prices on these starts only. A sharper map would have to leave the searched rational coordinate or change what is priced.

**P.** Record the three separate costs and the exact paired flags. The lift bound on the actual wide alphabets is strongest on selected low-leverage cuts, not a supremum over all extensions.

## R5.6 — distinguishing an angular cancellation from critical finiteness

**H (outcome).** Test the same signed b data through a binomial transform at the central angle, and check that the thin multiplier does not silently inherit a functional equation.

**S (constraints / verification).** The actual Euler-tail estimates resolve the original signs through six and the central signs through ten. After using the common Euler denominator, both tiny thin changes are resolved for b through 13 and for u through 14. The genuine absolute sum mean for the block starting at six is strictly between .943 and 1.400. No uncomputed tail has been set to zero.

**M.** The localized central moment has a conditional stretched-exponential obstruction for the thin sequence. In contrast, the R4 quiet test cannot distinguish thin cubing even at infinite length: on the boundary the ratio is smooth and invertible, enough for the peak proof. Fricke cannot be transferred to the counterfeit. The virtual Adams pole survives arbitrary finite prefix replacement, but the patched function need not keep its twist equations.

**R.** Obtain one genuine sequence of supergeometrically small consecutive central signed moments without first proving critical energy.

**P.** Seal after independent finite tests. The first integrated calculation rejected 81 negative controls. Adding the cubic slope and radical controls gives 89 in the final pass. These do not certify the paper arguments. Gate C 0/6; no publication step.

## Round 6 · Attempt 1 · Finite row values and an integer relation

**Outcome / constraints / verification.** Seek one-sided escape past the two-population threshold, without a trace-density subtraction. Preserve the earlier ledgers and snapshots. The new chart run starts after 86 million with a one-million overlap and resumable ten-million shards.

**H.** Keep the ordinary-prime color descent of Lane 2 Round 7, adding the unmultipled A row at every retained auxiliary. Its unnormalized mean belongs to the additive span of a single finite alphabet with integer counts of size at most X. The proposed replacement for the final fourth-moment comparison is a short integer relation in a cluster of nearby arguments.

**S.** For h alphabet letters choose more than 3h+1 distinct arguments in one interval of polylogarithmic length with identical trace and determinant. Pigeonhole coefficient vectors of height at most the square root of X against h counts and the sum. Take the first nonzero integer moment of offsets. Lower derivatives cancel exactly. The next power is negligible even after paying the height. The dominant power is rho for a nonzero trace and 2rho minus one for trace zero.

**M.** At real rho equal to one half the zero-trace power becomes constant. Also a finite span with unspecified denominators does not give the small integer relation. The rank proof must transfer actual attained values and include the unscaled A chart.

**R.** Verify the single-population recursion, especially the required residue classes and unramified ascent. Check the virtual twists and determine what is forced at the actual low pole without assuming its real part large.

**P.** Use one population and test the signed coefficients independently. Do not infer the asymptotic response from any finite prefix.

## Round 6 · Attempt 2 · Integral flags and product price

**Outcome / constraints / verification.** Test the marked price on the actual degree-eight starts and the earlier stress levels. Preserve the distinction between a full cusp lattice and a saturated sign projection.

**H.** In each sign let V be the saturated coefficient chart and h its primitive eigenline vector. Compare the pivot determinant, least multiple of h on the pivot basis, and exact real cube price. Work in the tensor product of three degree-eight copies and one degree-48 copy. Integral kernel vectors on individual coordinate lines span the product kernel over the reals. Rounding there after taking powers has cost linear in the power for each fixed frame.

**S.** At 2370i and 4830bi the pivots have indices 1 and 2, but the single-basis lifts have heights 4827 and 4427. Both searches give height-one rows on 62 indices. Rational duality checks put the prefix costs above 7 and 12, the augmented costs below 1. A second modular-symbol computation checks the operators and the Betti cups. Full infinity pivot indices at 110, 330 and 690 are 6, 34590 and 10878590160094593022464.

**M.** The tensor limit removes rounding loss, but the real marked price still involves the primitive response. An unmarked Wronskian by itself does not compute this response.

**R.** Bound the combined primitive price below the strict power threshold by an independent estimate on the tensor. Check whether the explicit integral Brox lifts expose a common simplification.

**P.** Keep the exact tensor limit and record the cost of each gate separately.

## Round 6 · Attempt 3 · Arithmetic remainder after the old fixed-source lift

**Outcome / constraints / verification.** Attack the remaining simple factor J, keeping the valuation of the original progression at 2 intact and allowing any fixed omitted S.

**H.** On the squarefree J of degree M construct the degree at most 8M minus one Hermite representative B congruent to the argument modulo J with J(B) divisible by the eighth power of J. Correct B at zero by a constant multiple of that eighth power. This buys arbitrary local integral inputs there without spending an extra degree. A further moving prime is forced on a remaining simple factor. Separately count the entire small-prime repeat quotient by an intermediate square divisor.

**S.** The degree budget of the new parameter is 8M. Its forced charge is 7M plus a further 7/8 from the lifted prime. The old parameter thus has strictly more than 7/8 of charged arithmetic repeat. At size X a repeat above the square of X to the power a with repeated primes at most X to the power 1 minus 2a supplies a square divisor with root between X to the powers a and 1 minus a.

**M.** Moving modulus size alone does not pay the remaining degree-16 price. The counting argument has no estimate for arbitrary prime squares above the cutoff.

**R.** Control the large square factors outside the counted set. Test the lift and the count with exact small instances.

**P.** Retain both the new lower exponent and the exceptional-set decomposition.

## Round 6 · Attempt 4 · Actual late-index diagnostics and final checks

**Outcome / constraints / verification.** Distinguish the two genuine channels from the virtual one with absolute tail errors, and distinguish a finite diagnostic from an asymptotic result. Earlier ledger and replay bytes are protected.

**H.** In the forward window hold the shift h fixed across a Hankel matrix and let it grow linearly between matrices. The weight of a pole is its reciprocal distance in the signed coordinate times its reciprocal disk radius to the power of the shift ratio. For the computable backward differences instead multiply the Taylor function by a fixed polynomial with its zero in the Euler region.

**S.** The 606 million pilot still left zero in the first order-11 interval. At 1206 million the extended ledger has 60,741,361 good primes. The raw order-11 signs are minus, minus, plus. At both 11 and 12 the fourth-filter adjacent determinants have those same signs. The second-order comparison costs no joint-distribution assumption. The full [replay](replay_r6.txt) rejected 120 of 120 mutations including the filtered and unfiltered interval fields.

**M.** The degree-ten support estimate gives the new one-sided statement for beta above 333/400. It cannot be invoked at an unspecified low pole. The low-pole input and the separate moving-angle argument do give infinite virtual rank. No finite diagram proves a late block on the genuine channels.

**R.** Preserve the actual integer counts in a larger rank regime. Control the residual large square primes in the specialization. Obtain a mixed marked bound independent of the response itself.

**P.** Submit the [five-bucket report](ROUND6_REPORT.md). The scoped worker schema check and the complete checkout wiki check have separate roles because a legacy mathematical fixture is absent on the worker. No publication.

## Round 7 · Stage 0 · Scope and inherited hypotheses

**H.** Test the reciprocal row problem at a fixed Laurent coefficient, the joint Brox grid on the marked cubics, and specialization repeats of the positive mobile family. Outcome sought is a theorem or an explicit obstruction to a stated step.

**S.** Read the active corrections, v2 schema, R6 proof, the ordinary-prime integral and integer spectra of Lane 2 R8, and the exact-new projection and depth-three family in BIG7. Preserve all R1–R6 snapshots. Use separate worker checkpoints, including for falsified trial reductions.

**M.** The proposed larger predecessor range cannot be inferred from the product of two prime factors. Missing cells in two fibers already give nullity forty in the 10169 example. An integral sign lattice projection retains its old congruence spacing. Formal contact alone stops at the fixed-source bound.

**R.** Improve the actual-rank or density input while retaining attained values, isolate the joint real price, and test the large-square charge pointwise.

**P.** Use separate derivations and executable controls for all three. Gate C remains 0/6.

### R7.1 · Population and joint spectral direction

**H.** Use the component costs in the published Baker–Harman integral and the R6 short-relation finish. In the signed germ test, convolve completed doublet jets with each other and the six, retaining the entire bulk in each input.

**S.** Baker–Harman p. 356 immediately below (7.4) states three bounds 0.241, saving greater than 0.002, loss below 0.00004. Their sum is strictly below 0.23904. Preliminary outward arithmetic gives an endpoint in (0.83229751058,0.83229751059). In the strip the six has only simple zeros through 0.93. At a virtual pole of order k below 0.40 the doubled input multiplied by the six has remaining order at least 2k−1.

**M.** This uses the published components of a numerical sieve estimate. It cannot be attributed to an independent recomputation of its regions. The coupled germ addresses the genuine pair versus the same virtual channel in both slots. An individual genuine pole is compatible with cancellation by a conjugate-channel zero.

**R.** Certify the root gap, including its block version, and quantify the actual prime interpolation regime. A future individual test needs a divisor bound for one factor before forming a product.

**P.** Retain both tests. Seek an elementary variant using only the low zeros to reduce dependence on the global stack.

### R7.2 · A long Hensel lift and a second-order translation

**H.** Test the large-square residue criterion by directly enumerating sixteenth roots. Test for cancellation of successive terms in the two signed Brox displacements after dividing by the individual repeat quotients.

**S.** First scan found odd prime 67121 with 463297 squared dividing its sixteenth power plus 16. The normalized cubic displacements have candidate limiting values −3/2 and −3, with a possible second-order term involving log(27/16).

**M.** One prime square can exceed the unit-constant mobile budget. A fixed finite exception cannot disprove an asymptotic inequality with an unspecified constant. The two grids have different periods.

**R.** Verify a complete bounded lift census, a pointwise criterion after the moderate-prime truncation, and the nonzero logarithmic curvature of the joint translations.

**P.** Record the raw data and alternative checks separately before drawing consequences.

### R7.3 · Translation determinant on the sharp real frames

**H.** Keep the full Sturm prefix in the adaptive frame. Projection of the primal lattice onto the rational eigenline is unchanged at all cusps. Thus the integral response is the modular degree. Cube duality prices the real height by that degree divided by a distance of exponent two. This makes an exact exponent comparison possible.

**S.** The 90 grids and their three translations per grid are in `brox_r7.json`. On plus 17 the translation vector is (−133,−412,−824). Both cubic sizes are below .021. The normalized cubic difference is positive in 89 of 90 cases. Minus 3 has reversed sign. Worker factorization was rerun after silencing the printed function definition in its output stream. All 20 shared starts reproduce the R6 translations.

**M.** The unrounded period coordinates share the constant direction (−3/2,−3) and their inverse-log terms also align. The next difference has coefficient log(27/16) divided by 256 or 128. It survives rounding when the smaller translation is polynomially large. With small translations the integer determinant can vanish.

**R.** Bound the weighted integer determinant in this large regime. Any subpower argument paying only the bounded fractional parts must first control the unbounded period indices.

**P.** Compare positive-part prices after rounding, including the case when the degree-eight coordinate rounds to zero.

### R7.4 · Short lifts on the odd source

**H.** At an odd split prime test the order of the residue of the fourth power divided by two together with one moving-base Fermat quotient.

**S.** Through one hundred million there are 720006 primes congruent to one modulo 16, 360211 admitting roots and three short positive lifts. The only odd one is 67121 at 463297. Its Fermat quotients for the argument and two are 232027 and 1514, and the two side values are both squarefree. A prime-proof factorization and all sixteen second digits are retained.

**M.** The product obstruction can occur entirely in one large prime, even with trivial small repeat product. The resulting finite coefficient exceeds both 1/16 and 9/128, without a uniform asymptotic conclusion.

**R.** Bound the joint size of exceptional moving-base Fermat quotients, including sub-source primes. Test a global tail argument only after it reproduces the odd lift.

**P.** Keep the exact finite reduction and the witness.

### R7.5 · Joint quiet blocks and sample thresholds

**H.** Use the common six as a short convolution mask on signed products, retaining each entire bulk. Reduce the needed leading block length with a positive difference of three Poisson tests at c=1.5.

**S.** The full Euler enclosures at translates 0, 2, 9 give difference in (19.0962,19.0965). Each leading orbit on the right, with a reflected point charged if off-axis, costs more than .55 for each leading location. The compulsory center costs more than .60. The sample program counted 16448039 and 32098458 primes respectively. At the second scale the smallest log fiber among eight counts was 8019931.

**M.** The first-scale cardinality does not meet the two-support bound. This gives no rank-deficiency conclusion. The signed product uses all earlier doublet coefficients through convolution, even when the final six mask uses a short interval.

**R.** Isolate an individual signed factor without paying for a possible compensating zero. For the row descent, crossing a new fixed exponent still calls for a better sparse estimate or a new predecessor theorem.

**P.** Preserve both scales. Reuse existing worker checkpoints after the connection reset.

### R7.6 · Recovery, fixed-width solver and hostile checks

**H.** Instead of approximating the full six, allow the order-three denominator for its first three simple zeros to vary in an interval. Use a confluent Vandermonde bound uniform over the fitted polynomial.

**S.** All four experiment stages survived the worker replacement on the retained volume. The first integrated run rejected 170 changes. The added rational solver gives a zero optimum at the known simple pair and center, positive optima on double pairs, and 7/150 on the double center. It preserves the value after deleting indices below n−3. The final full worker replay regenerated all five receipts and rejected 202/202 distinct changes, of which 151 violated explicit invariant checks and 51 disagreed with regenerated fields.

**M.** A fitted polynomial can nearly cancel the leading term of a double-pole sequence at one index. Counting full multiplicities and using 66 output positions avoids that inference. This test consumes 69 product coefficients and no exact zero data. It still allows an individual pole compensated by its partner. The separate sublogarithmic shifts break ties in a single complex output when the six mask is retained.

**R.** A one-channel test needs an additional independently justified order inequality. A sharper selector estimate needs growth control of the weighted translation determinant in the positive-exponent regime. A mobile family needs a uniform weighted bound on the screened digits or infinitely many controlled violations.

**P.** Keep the 69-coefficient test, exact price comparison and finite short-lift census for independent audit. No earlier artifact changed.

## Round 8 · opening tests · 12 December 2026

**H** Use independent spin inductions with a common low-divisor fit. For the marked starts intersect the two nearest-integer strips. On the large-prime branch combine a short-lift search with norm-equation spacing.

**S** Read the current errata, Wave 21 strategy, R9 pole and population gates, and R7 receipts. The worker holds the previous five receipts. Use fresh segmented counts beyond the old prime cutoff.

**M** Product cancellation is compatible with a pole in one factor. The fixed-source wall applies to contact, and the finite short-lift maximum does not determine an asymptotic exponent.

**R** Detect opposite orders without assuming individual entirety. Classify the determinant exactly and bound moving exceptions. Estimate the exceptional set of prime squares beyond the argument.

**P** Keep the three stages independently resumable under `phase2_lab_r8_ckpt`. Test candidate implications on compensating local germs before applying them to the actual arithmetic.

## Round 8 · segmented lifts and logarithmic strips

**H** For each split prime use two base-prime digits through four squarings. For each signed cubic compute the nearest integer using the hypergeometric logarithmic series at the smaller gap.

**S** `segments_r8.json` counts 24,873,591 primes congruent to one modulo 16 and 12,435,525 with roots through 4,200,000,000. The only three short solutions remain the R7 solutions. `strips_r8.json` gives counts (36,0,8,1) and (30,1,14,0) for the two strip failures with bit weights 1 and 2. Only the minus starts at 3, 5 and 7 require any positive-degree series term.

**M** A rounded reciprocal vanishes when aligned and defined, and can be singular at plus 3. At every nonzero determinant with prime above three its reduced numerator retains the moving prime. The normalized unrounded logarithm has a different limit from many rounded rows.

**R** For a separable fixed polynomial isolate repeat factors above the argument scale, retaining the weights of each marked branch. For the square problem bound the exceptional cofactor range with a uniform determinant spacing inequality.

**P** Preserve the prime-count segments individually. Next test the anti-invariant product `(U−V)²` and the signed two-channel fit at a common divisor.

## Round 8 · low divisor, actual norms and sampling

**H** Couple $ab$ to $(a-b)^2/5$ using the same real cubic mask. The entire companions $U^2,V^2$ are independently induced Euler products. The anti-invariant square $(U-V)^2/5$ packages both. On a nearest imaginary pair the derivative in the radial variable has a nonzero imaginary component. For sampling, take divided differences separately inside each fixed cofactor character and reduce modulo the prime above the large predecessor divisor.

**S** `products_r8.json` confirms all 19 early centre-test signs are positive, 88 bounded order fixtures and exact joint optima on three windows. The initial finite polynomial fixture needed zero padding to cover the full window. `rank_r8.json` gives 22 prime observations at modulus 83 of rank 22, with just 11 observations on each cofactor fibre. Four CRT norm checks use the ledger traces at 3, 13, 17 and 23.

**M** An interval optimizer can cancel one real component of the highest pole coefficient. The transverse term survives, so distinct locations suffice. The fitted square exposes opposite orders even though the bare induced product inequalities allow them. The new rank argument controls the largest frequency count in a single cofactor character. A whole large-prime character coset can still cause a missing-cell ambiguity.

**R** Bound the true late central signs or the true joint window. Exclude a dense coset of denominator zeros with companion double zeros on a positive fraction of predecessor primes.

**P** Preserve the old published endpoint and the distinct preprint endpoint. Test the moving-parameter sieve jointly with the square-lift cofactor counts.

## Round 8 · split-prime closure after the architectural steer

**H** Use the exact nonprincipal support split of [Fable §4.1](../../wave-20/fable52_breakthrough_blueprint_v2_review.md#L88-L99). First try trace-zero means until the denominator-two exception. A split prime instead gives a quadratic with exactly one root in the radius-p disk, so run the whole closing argument with split primes alone.

**S** The normalized products on squarefree split moduli give a finite-dimensional cyclotomic space of multipliers. Apply six exponentials to the quadratic roots. Once the exponent is rational the small root is fixed over the field of means, so central inertia excludes every rational in $(1/2,1)$. [Split controls](split_r8.json) include the fourth-root sign at eight actual split primes, 91 bounded B-type order vectors and strict margins at $.7205$.

**M** The companion twelve must have a double zero at a B-type frequency. The paired doublet product loses that pole. The squared difference has twice the pole order. The degree-six count applies to H-type twists, and leaves the B-type count unresolved. No stacked systems are needed.

**R** On a positive proportion of predecessor rows, prove a power saving from r for the largest B-type coset. At the low divisor, bound the actual late signed coefficients.

**P** Keep the entire split-prime closing lemma and the H count separate from the conditional $.7205$ escape. [Section 1.5](ROUND8_REPORT.md#L132-L183) gives the calculation.

## Round 8 · moving exceptional sets and replay

**H** Extract $d\operatorname{rad}(d)$ at the first threshold crossing. For $r^{16}+16=s y^2$ bound the number of arguments per s by integral determinant spacing, then count s in the splitting semigroup.

**S** The separable degrees are 64, 64 and 32. The discriminant is $2^{124}$. All 165 splitting primes through 25,000 pass an independent polynomial gcd check. Each dyadic block gives at most four arguments per sign class of y modulo eight for fixed s. This yields $O(T/\log(2T)^{15/16})$ pairs with $s\le T$.

**M** The number of admissible cofactors is still large in the middle range. No generic polynomial contact is used. The first replay needed a corrected nested index for the joint-fit mutation fixture. The expanded final run rejected 604 distinct edits, 555 directly and 49 by regenerated comparison. The preliminary 518-control run is included in that count.

**R** Control large-prime coincidences in (11) and the remaining middle-range square lifts on arguments.

**P** Keep the six receipts and segmented files under the round identity. No universal anchor moved.

## Round 9 · first checkpoint

**H** Restrict the two equations for a companion double zero to one order-r coset. Test the exact helper-prime norm there. Use the existing oriented chart for the signed centre test. Compare the centered finite-frame inequality on the actual selector chain and isolate the middle square range.

**S** The active plan, errata, v2 schema and *period-frame supplement* *(private archive)* are pinned at `afd74e6`. Fresh working directory `phase2_lab_r9_ckpt`. The earlier chart and segment checkpoints are intact.

**M** The extra derivative is a second value constraint but the conductor exponent is twelve. Projection onto a single coset requires tracking aliases in every moment. The centre test concerns the restored product. Earlier systems and other seats' derivatives are excluded.

**R** Establish a power saving for actual B-type twists in one coset, or the sharp loss of the specified analytic inputs. Quantify the remaining moving square range.

**P** Stage new receipts independently. Reuse only authenticated earlier inputs.

## Round 9 · new centre horizon and interpolation candidate

**H** Use a common logarithmic error for the ten and isolate the linear and quadratic parts of the doublet difference. At one fixed pole try a dual interpolation theorem for arbitrary bounded coefficient packets on actual moduli.

**S** Rebuilt the degree-ten prime moments from the 60,741,361 oriented ledger entries and added 4,011 higher prime powers. The common tail certifies $T_0$ through $T_{31}$ positive. Separate majorants reach 29. The actual difference square has signs positive through six and negative at seven through eleven.

**M** The next interval includes zero. A double zero at one point is two linear conditions. Controlling only bounded coefficient size may allow simultaneous interpolation of both. The proposed lower estimate for the dual norm uses fourth-order independence of residue groups, truncating unusually large values before applying the fourth moment.

**R** Prove uniform comparability of weighted first moments at length above $X^4$ with the independent model. Test simultaneous interpolation with an actual arithmetic prefix and isolate precisely where Euler multiplication is lost.

**P** Preserve the calibrated centre calculation. Use the proof and finite tests to assess the information content of the restricted sieve.

## Round 9 · large-prime arithmetic and finite frames

**H** Weight the square cofactor by the number of roots at each small prime. On a typical argument the deleted large square leaves this weight in place. Use the two equal-sign rows 2730k and 2730l for the finite frame.

**S** The root-weight logarithmic mean is $\log16$ for the Galois binomial. For real-root polynomials in a fourth power the mean is at least $3\log(2)/2$ by the two classes modulo four. A second moment uses primes up to $X^{1/6}$ and products up to $X^{1/3}$. The two rational newforms have signs $(+,-,+,+,+)$. The first three signed terms of the selector give a common line, so the rest of the unchanged word supplies the second direction.

**M** Mean log weights alone require an exceptional set. A local translation of the arguments at a distinct split prime for each start can force a large square while preserving complete-period counts. This tests an input class only, since the translated argument need no longer be diagonal.

**R** Check the entropy constant and polynomial irreducibility, retain the prime-argument denominator, test the exact frame against both centered inequalities and the inverse deficit.

**P** Preserve an actual block partition of the selector with one scalar on the full projected map.

## Round 9 · simultaneous interpolation

**H** On a dyadic interval longer than $X^{4+\delta}$ compare the first moment of a sum of character packets with independent uniform residue groups. Normalize the total absolute coefficient mass to one. Cut each variable at the common level t with aggregate truncated quadratic expectation $1/64$ after scaling. Write A for total large first moment.

**S** Single-large events give a lower bound of order A by pairwise and triple independence. When A is small compared with t, second and fourth moments of the truncated variables give order t. Fourier projection gives $1\ll\sqrt M\,t+K A$ with M rows and K per prime. Smooth summation supplies the first four joint laws to arbitrary power accuracy. Fixed jets follow by localizing around a maximal interpolation node in $\log(n/N)$.

**M** This allows simultaneous interpolation at the ten and twelve lengths. It does not give Euler coefficients for the appended tails. In particular a short nonzero mollifier preserves the manufactured zero orders.

**R** Test the derivative direction and the exact helper transfer independently. Price the true arithmetic prefix before appending bounded tails and keep coset-size assumptions explicit.

**P** Compare packet sharpness at the full population, one coset per modulus and the actual helper matrices.

## Round 9 · symmetric completion, cofactor entropy and actual projected rows

**H** Replace a sharp packet by the exact theta split at one. For a degree J gamma product write $W_s(u)=\int_1^\infty f(ut)t^s\,dt/t$ with f its inverse Mellin kernel. Change the same real coefficients on $N<n<2N$ on both halves, keeping all root numbers and the dual functional equations.

**S** The Mellin transforms of the jet kernels are the gamma product times $i!/(z-s)^{i+1}$. Distinct forward, reflected and conjugate points give independence at all positive scales. Compactness supplies a finite grid of full rank for every conductor ratio in a fixed compact interval. For independent centered residues the first-moment norm is unconditional under bounded scalars per prime by symmetrization. Parity splits by replacing the unit by its negative. This lets a common maximizing grid node work with varying prime-specific scales. Use the same fourth-moment comparison also on derivatives in the scale, integrating their absolute sum over the small grid interval.

**M** The model keeps the actual tails on both sides outside that interval and exact entire reflection, but the modified theta functions need not unfold to the modified Dirichlet series. No new zero of a genuine L-function follows.

**R** Test kernel independence, reflection and the sharp alias obstruction numerically. To beat the exponent, use unfolding or coefficient multiplication on the transition itself.

**P** Bind the strongest obstruction to the two-sided split. The frame run identified [blocks](frame_r9.json) $(-1,-1),(-1,-1),(1,1),(13441,1)$ and one scalar 32. Its observed deficit forces tightness above .21389.

## Round 9 · quartic orientations

**H** For the quartic factors in $t=p^4$ label each prime of the square cofactor by the selected root t. At each label all four linear factors have fixed valuation parity outside finitely many primes. Adjoin their square roots. Differences and sums are units outside a fixed set, giving a unit equation in bounded degree.

**S** All ten selector polynomials are irreducible with real places. Each selected t has two or four fourth roots at a good prime. Counting labelled cofactors by the full number of fourth roots gives a linear weighted sum. Truncated inclusion-exclusion on exactly-once small divisors gives explicit logarithmic savings. For the degree-sixteen binomial, the gain is valid at the old cutoff divided by a further power of the logarithm, including prime arguments. [Arithmetic checks](arithmetic_r9.json) also verify six orbit swaps at marked primes.

**M** The exact local conjugations preserve joint root data but change evaluation on the rational diagonal. The new upper estimates apply to products of squares, with no conversion of a general repeat into its square.

**R** Control the moving middle where a single quartic square carries weight four, or exploit actual common rational evaluation.

**P** Keep the unit-equation proof for both G factors and all four endpoints. It has no dependence on a reciprocal Pell formula.

## Round 9 · strengthened price and helper checks

**H** Use the exact dual norm with a global Euclidean budget and maximum per-prime sum of target magnitudes. Test a single helper on all polar orders in the truncated Laurent module.

**S** On arbitrary M prescribed rows with $M\le X^{2bd}$, $b=5,6$, the powered short-block large sieve and Hölder give Euclidean norm $X^{bd+o(1)}$ for the genuine jets after division by $N^\beta$. Summing squared per-prime absolute sums costs at most an extra X. Remove $o(X/\log X)$ moduli by a slowly growing subpower factor. Hence one common perturbation interpolates every requested row on the remaining primes. This works for every nonprincipal character on the twelve at $\beta\le5/6$ and on both degrees at $\beta\le4/5$.

**M** Complete theta reflection alone permits these zeros. The prescribed packet need not unfold. An independent exact calculation at 83 certified two six-point kernel solves. At a trace-zero helper the Laurent operator is cyclic on every active frequency of a pole, with Jordan length its depth. Actual norms from powers of the same helper collapse by parity, so they cannot be counted as repeated applications of this operator.

**R** Use the vanishing of the actual theta inversion defect across the transition or control the rank of the polar-vector orbit. Test this against the full degree-twelve reflection model before counting a derivative gain.

**P** Write the weighted form and per-modulus deletion into the proof. [Packet checks](packet_r9.json) save the exact rational and interval fixtures.

## Round 9 · moving mesh converse

**H** Impose actual theta inversion at small arguments. The forward kernel has a logarithmic power expansion at zero. In a bounded transition interval, finitely many powers suffice to extrapolate to the entire jet integral with a power-saving error.

**S** Use $J=2b,\ M=\lceil K\log X\rceil$, $R=J(M+1)$ equally spaced logarithmic probes from $(\log X)^{-3b}$ up to $(\log X)^{-2b}$. On the reflected side the kernel decays as $\exp(-c(\log X)^2)$. Move the gamma contour to $-e-2M-1$. After dividing by $t^{2M+e}$ the error is at most $N X^{o(1)} C^{M+1} t/(M!)^J$. The truncated scaled sequence has nodes $\exp(-2(M-m)h)\le1$, each of multiplicity J. Hermite interpolation of $z^k$ at these nodes for $R\le k\le 6R$ costs only $\exp(O(R))$ in coefficient sum. At $t\le(A\log X)^b$ the factorial cancels the logarithmic powers and choosing K large gives any fixed power saving. Beyond it the kernel decays directly.

**M** Scaling before interpolation is essential. A uniform unweighted error on the full probe interval loses a factor $(\log X)^{2bM}$. The argument controls a difference supported in a bounded ratio window. It cannot treat an unknown contribution from every smaller coefficient.

**R** Quantify the complementary contribution outside that interval on a genuine B-type coset.

**P** Add exact repeated-node fractional extrapolation checks and separate the fixed-grid obstruction from this logarithmic-mesh rigidity theorem.

## Round 9 · closeout and residual tests

**H** Separate genuine identities, bounded transition changes, and the actual signed centre. Use a labelled cofactor count for every selector factor. Verify the frame on the same chain in both projections.

**S** [Report](ROUND9_REPORT.md) and [replay](replay_r9.txt). All four receipts regenerated on the worker. Of 594 distinct negative controls, 507 were rejected by direct invariants and 87 by regenerated values. At q equal to 83 the two confluent determinant log floors are −125 and −141. The helper fixture has support 32 and total depth 63. The 2730k grouped Walsh image has factors 32 and 430080. The true centre is positive through order 31. The degree-sixteen upper square cutoff has log-power limits $\log(16)/2$ for odd integers and $(\log(16)-1)/2$ for primes.

**M** The supported interpolation retains fixed split data but lacks unfolding. Full theta inversion detects a power-sized repair through the moving mesh. The signed outside coefficients remain costly. Uniform subpower selectors and the arithmetic middle square range remain open.

**R** At one genuine B-type coset control the signed sum from outside the transition interval after pairing with the helper correlation. Quantify cancellation before taking absolute values.

**P** Preserve all prior snapshots. Keep the separate analytic and finite evidence in [the index](MINING_INDEX.md). Gate C remains 0/6.

## Round 10 · Euler data, genuine inversion and the signed order

**H** Identify the exact information missing from the moving mesh by restoring Euler products and opposite poles first, then imposing a global analytic identity.

**S** [Report §§1.0–1.2, 1.12–1.17](ROUND10_REPORT.md). On the true exterior the two helper terms give the autocorrelation at twice the shift. Omitting this term changes the two exact fixtures. On true B rows the multiplier is bounded below. Sparse common Euler arrays attain the previous power even with finite split averages, but fail a repeated-helper identity. The genuine functions give a signed tiny-cluster estimate. The new route to a population bound uses the actual induced Hecke line, one phase-weighted prime in the amplifier and both degenerate costs. An unmatched rank-two Mellin object saves on the common twisting variable. On matched pairs the Cayley transform gives a linear space stable under inversion, letting a short numerator constrain the denominator as well.

**M** A separate pair of auxiliary places was more expensive. A single place suffices after the sixteenth moment of the reflected phase on the target coset. The new proposed boundary is $.8316528784291842\ldots$. It still leaves $.795$ beyond the two competing length inequalities. Under ERH the unmodified files need a signed order estimate on the line.

**R** Test whether a cluster weight surviving the reciprocal seed can separate the compensation detected by (38). On the line use the split reference on three disjoint companion windows, preserving the sign of the marked fourth window. Require an integral realization of the four factors before applying (30).

**P** The [reciprocity](ray_r10.json), [local moment](motohashi_r10.json), [archive](atg_r10.json) and [tensor](capacity_r10.json) receipts include directed power bounds, phase damage and nonsplit labels. The proposed global estimates need independent review.

## Round 10 · Sections and authenticated lifts

**H** Seek argument savings by freezing all but one balanced field coordinate. Test actual lift prices before using spectral floors.

**S** [Report §§1.3–1.11](ROUND10_REPORT.md). Two determinant constructions remove $[31/32,1.007]$ and $[7.3544,\infty)$ in square-root exponent on c off a power-saving set of arguments. The trusted effective abc comparison gives the coefficient-one bound uniformly, and a separate consequence for the entire joint law of repeats. In the actual 19-dimensional Hecke image the weak spaces have dimensions seven and thirteen in the two metrics. The full mark has a strictly positive exposing functional on all signed generators. All 2112 labels are compulsory at height one. At height two there are two whole signed solutions. On the centre the projective majorant gives four more positive coefficients.

**M** A real pair price of $672/673$ fails upstairs. A lost generator can preserve the Smith lattice and still increase all the real prices. The all-cut tensor argument discards a tiny isotypic exceptional part before using the same exterior minor at every place. None of these observations bounds a moving loss without a marked comparison.

**R** Reject any cost argument which omits the actual integral index, support or heights after lifting. For MEB retain the composite-square and cubic-prime alternatives in (28a), with the quartic assumption stated there.

**P** [Twelve-receipt replay](replay_r10.txt) · [reproduction](ROUND10_REPORT.md) · [verifier](scripts/verify_r10.py). No Lean or universal closure claim. The Gate C and Gate D baselines and open corrections are in the [checkpoint](CHECKPOINT.md).

## Round 10 · all the omitted conjugates

**H** Recover a power saving by charging each missing coordinate in the affine variety, before imposing real direction boxes.

**S** [Report §§1.18–1.21](ROUND10_REPORT.md#L1950). Failure to have a point where one conjugate alone vanishes gives a bounded-degree membership certificate. Interpolation on the sample bounds the possible norms. Otherwise every prefix retains such a zero, and the corresponding pole orders in (74) add the relative cost $kU/Q$ per omitted index. In the other direction the unused radicals contribute $k^{d-h}$. The two prices and the curve and surface estimates imply (63)–(64). This extends the preceding notebook entry and removes its quartic assumption for (28a).

**M** The first h pairs supply the initial Hilbert coefficient. Starting the extra sum at h would double-count a pair. Restrict to the zero on the actual prefix so its projection cannot contract the needed divisor. The d-dimensional prime selection has to retain the full kernel before and after deletion.

**R** Audit (72) with its moving coefficients, the term $UQ^{m-1}/(UV)^m$ on the restriction and the reverse Kummer field degree. Test whether the two remaining density events can be controlled in a common argument count. A theorem on almost all moduli alone is insufficient.

**P** [Exact thresholds, four rank examples and revised prices](powers_r10.json) · [thirteen-receipt replay](replay_r10.txt). All new paper arguments remain unchecked.

## Round 10 · sparse signed poles and an actual cuspidal constituent

**H** Test whether a sparse pole population in a finite Weil family controls all the congruence discrepancies in the same norm. The desired result would change the analytic input to a class of literal Euler witnesses.

**S** [Sections 1.23–1.29](ROUND10_REPORT.md#L2285). Use a sum of normalized hyperbolic ball integrals. Radial orthogonality handles all unit heights at once. On top-field ERH the packet width can adapt to the local log derivative and to the reciprocal. Reduce the past frame, evaluate the original wave at the present point and pass to an almost-everywhere limit. The weighted stable shifts (98) protect the norm. The finite-cover argument retains the actual determinant and supplies [the sieve (101)](ROUND10_REPORT.md#L2619).

**M** Taking absolute values before the radial integration loses a power. Almost-everywhere convergence does not guarantee positive norm. A literal Hecke sum on the smaller quotient may lack covariance until one proves the character relation. At the analytic end, (102) takes its prime limit at fixed height.

**R** Review each of those transitions. Seek a simultaneous bound (103) for the finite list, preserving signs and the order of limits. The finite-list result does not give the two-ended estimate (43) for each separate member on the line.

**P** [Finite controls](flow_r10.json) · [fourteen-receipt replay](replay_r10.txt). These additions remain unchecked.

## Round 10 · retaining the principal component

The nonprincipal Fourier equations leave exactly the three-scale principal term in (113). A pair of determinants takes differences of upper translates. A second identity with three pairs of primitive rows recovers the Fricke defect at a fixed lift. The [diamond calculation](ROUND10_REPORT.md#L2777) uses the literal Hecke recurrence and a finite-order multiplier, so inversion is algebraic. Iterate the resulting finite identity after charging the hyperbolic displacement of each term. Ball inclusion alone loses an exponent of one half. The [short-interval calculation](ROUND10_REPORT.md#L2706) reduces that loss below three eighths under top-field ERH for all twists. On the right of the line every coarser dyadic centre above a leaf is good. This allows a single contour with horizontal joins and a logarithmic exponent independent of the fixed conductor range.

For a lower-left entry $NC$, first choose $a<0$ congruent to one modulo four. The sign of C can then be changed by passage to a signed prime in a fixed progression to make the Jacobi symbol positive. The order k of a at that prime is odd. Two lifts produce simultaneous multipliers a and $a^{k+1}$ in the same progression, reducing the allowed residue proportion strictly below one half. A finite union of other progressions covers enough auxiliary primes to make that strict improvement survive the larger sieve. See [(119)–(123)](ROUND10_REPORT.md#L2858), [controls](scripts/transfer_r10.py) and [arithmetic](transfer_r10.json). The resulting exponent is an existence result with very large possible constants. The missing input is an upper bound for actual signed populations.

## Round 10 · from an Euler wave to a congruence level

Work backwards from [row 04](../../../statements_only/statements_only/ArtinHolomorphy.lean#L31-L51). For a scalar-at-infinity doublet the [weighted Gram matrices](ROUND10_REPORT.md#L2936) turn the sign question into boundedness of one ordered eigenvalue. The metric comes from a boundary integral of a single finite-dimensional orbit piece. The log determinant has a bounded gradient and signed Laplacian on a finite-area surface. This forces a constant metric on the quotient by the kernel. Iterate to obtain unitary pieces. The actual Hecke recurrence forces congruence on them. A control caught that $p\equiv1\bmod m$ alone need not annihilate the lower power. In [(130)](ROUND10_REPORT.md#L3001) choose $p\equiv1\bmod mN$.

[Harmonic one-forms](ROUND10_REPORT.md#L3035) kill equal pullbacks once the cusp periods vanish. Applying this separation to each difference coordinate independently leaves at most a single additive period. The independent square roots of splitting primes eliminate it. This is a genuine use of the arithmetic and complex realizations of the same period space. It does not bound its analogue in the analytic problem. The [rank code](scripts/rank_r10.py) computes the pullback differences by a tree quotient with two finite vertex stabilizers. The full-rank minors in the receipt are finite results.

The earlier odd-cycle proof gains a fixed power over one half. The new [nested-divisor proof](ROUND10_REPORT.md#L3096) uses the stronger finite-index descent instead. An infinite-index stabilizer occupies arbitrarily small proportions on some fixed upper-right columns by mixing. Ratios of nested divisors then give arbitrarily large families of disjoint residue sets, yielding (137). The existence of other poles at the same conductor is not required.

## Round 10 · where actual multiplicativity enters the height test

**Question.** For the literal [Artin clauses](../../../statements_only/statements_only/ArtinHolomorphy.lean#L31-L51), could a failure on a scalar doublet hide on very few primitive twists at each low height? Start with a fixed failure of the congruence law, using (110). The [two-row identity](ROUND10_REPORT.md#L3197) has two different Fourier labels. With every primitive conductor retained, the dilations in (146) pair exactly about the square of the cofactor. Smooth summation in the other row then loses only a square root. The tail is summable and (151) has a fixed positive lower bound.

**Separation of hypotheses.** For [the unconditional contour](ROUND10_REPORT.md#L3304) move the kernel after expanding one finite dyadic block. For [fixed height under top-field ERH](ROUND10_REPORT.md#L3429) first use the conductor mesh to bound whole packet boundaries. The second-moment estimate at growing positive radial parameter is too expensive. Instead split by the first dyadic block containing a prime factor, put the full totient ratio on that short polynomial and bound the repeated primes separately. The [first moment](ROUND10_REPORT.md#L3369) has polynomial growth in the log radius on the interval needed for (160). This gives a signed test on an entire height range independent of conductor. The missing implication is a density upper bound after the fixed-height prime limits in (102).

## Round 10 · equality in the opposite cusp projection

For the [interval implication](ROUND10_REPORT.md#L3506), the second wave on each reduced label is a value of the original contragredient at a horocycle of height comparable to the inverse square of the denominator. Use the full frame with its boundary coordinate x. Formula (176) accounts for the label density, the Jacobian and the volume including the cusp width h at the larger level. A log average makes the bounded shift in the cutoffs harmless. This gives a [weak projection](ROUND10_REPORT.md#L3628) with values on the whole quotient. Weak convergence alone does not transfer the recurrence.

If a frequency interval has vanishing relative twist count on one sequence of conductors, then each fixed nonconstant horizontal coefficient agrees after filtering in that band. The growing number of coefficients needed for a norm comparison is expensive near the other cusp. Put the full test polynomial on a prime factor larger than all its indices, use (170) after conductor limits and only then increase the number of modes. This protects the positive radial tail while a thickened frame integral protects the angular limit. The two opposite [norms coincide](ROUND10_REPORT.md#L3688). Only then apply the literal Hecke sums at the [correct period](ROUND10_REPORT.md#L3762). This transfers one signed band to all good primes, subject to independent audit.

## Round 10 · why one-sided decay is enough for the signed phase test

The [angular derivative](ROUND10_REPORT.md#L3827) recovers the parity lost on a vertical axis. A positive power of a twist phase changes the top row and the width on the modular surface. A negative power selects multiples of that prime power in the original Fourier labels. The first operation has a uniform norm bound. The second gives exponential decay in the exponent after passage to shrinking horocycles by [a rational translation estimate](ROUND10_REPORT.md#L3852) with the determinant components averaged. The two bounds have to be uniform in the exponents at every other chosen prime. This gives [one-sided analytic continuation](ROUND10_REPORT.md#L3912) for scalar tests of the coefficient vectors. Vanishing against all smooth functions inside a product of open arcs forces the constant coefficient to vanish. It suffices to do this after taking the conductor limit and before shrinking the angular box. No assertion about phase arcs shrinking with conductor follows.

## Round 10 · from bounded spectral support to the scalar comparison

In [the limiting law](ROUND10_REPORT.md#L4038), a bound on the number of distinct poles in an interval limits the support of a distribution, even if pole orders grow or poles coalesce. The negative radial side gives a bounded second moment. On the other side only the first mean is needed, by applying a Lipschitz cap before recovering the mean square of the amplitudes. Thus a bounded number of frequencies gives a square-integrable uniform envelope.

Pair that wave with the actual direct coefficients **before** summing absolute values. Conditional on zero coordinates, parity and the divisor weight, the phase marginal is a product of Haar measures. It need not be independent of the limiting wave. In (198) the normalized Euler sum has a vanishing first mean. Tilting at a random frequency gives positive fluctuations larger than the cost of restricting to an interval of width $1/\log B$, infinitely often. This proves the first mean by a probability change alone. Truncate the envelope to get [the scalar pairing](ROUND10_REPORT.md#L4074), then use the same opposite cusp norm. This is exactly where a fixed bound helps. Almost sure finiteness by itself would not justify the assertion about that envelope.

## Round 10 · how the dual wave handles deleted small primes

At a prime dividing the conductor, negative powers of the character have no ordinary phase interpretation. Split first by the exact set S of omitted primes. The standard large sieve on its own loses the reciprocal density of that set. In [the two-dimensional lattice](ROUND10_REPORT.md#L4160), either the short basis permits counting every class modulo the small primes, or there is a short primitive direction. A sampled reduced fraction cannot be parallel to it. This forces **both** an upper and a lower bound on the corresponding cusp height. After changing from averaging conductor to averaging the common coefficient length, widely separated radial shifts have disjoint bad height ranges. This gives the [pattern factor](ROUND10_REPORT.md#L4213) without any assumption about escape of mass into the cusp.

For each pattern approximate the inverse fourth root of its tilted second moment, clearing denominators using only active primes. In the sum of the bounds the patterns are distributed by independent deletions of probability $1/p$, with almost surely finite reciprocal sum among deleted primes. Thus the critical variance survives. [The limiting defect](ROUND10_REPORT.md#L4271) tends to zero in first mean on the negative radial end, even after filtering. A nonzero [frequency support](ROUND10_REPORT.md#L4316) then has no isolated point. Its carrier in the limiting closed pole sets contains a perfect subset on a fixed positive mass of the selected rows whenever matching fails.

## Round 10 · why a half-width strip is possible

A full strip with edges just beyond zero and one would naturally weight a pole by $e^{-\pi|\gamma|}$. Retain a direct polynomial of length $X^2$ on the dyadic conductor block. The large sieve on its tail at $1+b$ and the functional equation and large sieve at $-b$ now have the same affine exponent $1-2\sigma$. Clear the actual poles with a wide-strip disk product. At a point just right of $1/2$ the approximation is good after accounting for the loss on a small circle. A second disk product cancels the poles inside. This permits [the new contour](ROUND10_REPORT.md#L4390) on an image of a strip of width $1/2$. The weight becomes $e^{-2\pi|\gamma|}$.

The width increases near the middle and near both moving ends. The first increase preserves a nontrivial analytic frequency test in the limit. The other two let [the horizontal segments and the entire left tails](ROUND10_REPORT.md#L4522) absorb polynomial conductor costs. Keep the right polynomial through the extension of the right integral. Use [the first mean](ROUND10_REPORT.md#L4562) before sending the radial cutoff to infinity. Bounded charge makes the limiting multiplier nonzero. On those rows the limiting defect would have only isolated frequencies, impossible for a nonzero defect by (219). [The final compactness argument](ROUND10_REPORT.md#L4596) requires the unconditional part of the cusp comparison. The earlier proof from (155) to (168) is bypassed.

## Round 10 · from signed orders to a finite test

Use actual zero copies once each. The correction $C(s)=\prod (s-\rho)/(s-\zeta)$ removes the assigned poles. On the right, with $A=X^{2s-1}S$, write $A(C-1)=P+E$ as the proper principal parts and an entire remainder. The sign in [equation (243)](ROUND10_REPORT.md#L4678) is $+P$ on the tail and $-E$ on the corrected function. Expand in order of increasing real part of the assigned zero. The cost $m^{|2\Re\zeta-1|}$ allows repeated centres without dividing by a separation. On the left, $1/(s-\zeta)$ gives a **negative** integral with $e^{(s-\zeta)v}$. The [radial argument becomes $v-u$](ROUND10_REPORT.md#L4756). For the accumulated shifts one needs the simultaneous logarithmic average [in (241)](ROUND10_REPORT.md#L4634), since a pointwise limit followed by integration need not control a growing interval.

Under all-twist location use [a fixed interval](ROUND10_REPORT.md#L4817) and keep the number of distinct unassigned pole locations. Counting every unassigned copy gives a larger cost, now with an integral assignment dual. Its nonnegative Lipschitz tents have slope at most $\log m$. Interpolation and positive convolution at scale $1/(\log m)^2$ each cost a bounded amount against $O_J(\log m)$ absolute orders. In [the first-prime maximum](ROUND10_REPORT.md#L4849) keep both signs from the explicit formula, in particular the negative conductor term. Squared phases survive on $p^2=q^2\bmod m$. Omitting the extra factor at two fails on 16 moduli through 128. Giving unlimited capacity to positive copies lowers 21,269 of the 42,504 finite prices. [These controls](ROUND10_REPORT.md#L4919) test specific steps. They give no upper bound for the growing prime maximum.

## Round 10 · interpolation on negative components

In (258) a signed order is a Hermitian quadratic form on a common list of monomials. Near-coincident atoms prevent a stable Vandermonde inversion one atom at a time. Group successive gaps through $(\log m)^{-4}$, assign in every nonnegative component and use the disjoint-subinterval argument of (250) on what remains. Interpolate the **indicator of an entire component** with the contour in [equation (262)](ROUND10_REPORT.md#L5000). The local absolute count from a sinc-square test at bandwidth $\log\log m$ saves a factor $\log\log m$ in the exponent of the coefficient bound. This is what allows a polynomial prime range.

On the typical rows of (155), rescale a small arc by the integer $J=\lfloor(\log m)/(\log\log m)^2\rfloor$. [The geometric sum in (264)](ROUND10_REPORT.md#L5038) suppresses its other periods on the original inner arc. Degree remains $O(\log m)$, while the logarithm of the coefficient cost falls to $O((\log\log m)^2)$. For a fixed number of components the cross terms are negligible. The improved precision is for the completed entries. A bounded error in the sum of squares from (255) would be too large for this matrix.

## Round 11 · Measurements needed to see orientation

* [Signed primitive average](ROUND11_REPORT.md#L72). The large-divisor step needs the product of the complementary modulus and the least common multiple. The independent prime calculation has infimum $d-R\sqrt k$. In the fifth Adams comparison even the smoothed two-window polynomial (11) gives a negative mean. A positive operator of shifted Fejér–Riesz coefficients keeps this reading in the original metric. The fourth moment prevents concentration on a vanishing fraction of the eigenvalues.
* [Position versus multiplicity](ROUND11_REPORT.md#L366). Assignment is on copies, exceptional positions are counted separately and contours enclose the whole cluster. The sharper (34) draws its exponent from local counts. Lobatto and shifted Chebyshev nodes show its order in the count-only class. Poisson positivity on paired points and the actual Brox site perturbation expose different resolutions.
* [Completion](ROUND11_REPORT.md#L1569). One coherent choice per block and one measure for all tests. The zero-trace tail has positive interior fits with phase at low frequencies. It loses the opposite norm. The correction is (98) or the signed short-polynomial test (133)–(134). Keep the conjugate label, repeated prime powers and the reversed frequency. Location is needed on the necessity side of (143). Its saving is ineffective.
* [Transport](ROUND11_REPORT.md#L2384). The square root belongs inside the row average. This gives the endpoint in (81), with the weaker height weight beyond the cap, and a quadratic pair-only sufficient price (155). The example (157) distinguishes the minimized prices for different exponents in the allowed strip.
* [Growth](ROUND11_REPORT.md#L2497). Adapt the contour width to local failures. Transfer nonnegative path majorants under the strict character-length condition. An integrated square localizes the terminal prime sum at unit resolution. The two-point estimate supplies a single square-integrable envelope for the R10 scalar comparison. This is the part to scrutinize before using the improved rate.
* [Opposite models](ROUND11_REPORT.md#L2932). Switching pairs of conjugacy classes with one list across rows preserves the determinant, permutation products and top zetas. A single list for all conductors must weight collisions of odd harmonics by the reciprocal harmonic. Conversely the actual monomial orders allow opposite changes of entire copies on adjacent intervals with bounded first-moment prefixes. Each construction loses one essential engine of the genuine argument.
* [Marks and scale](ROUND11_REPORT.md#L1005). Keep the square column and divide the class average by seven for each R. The negative simple-base outputs are $-16,-125$ before doubling by the balanced lift. The conic evaluation has a sharp minimum base cost. Two crossing products recover primitive units with content supported on the input primes up to the fixed scalar.

[Finite evidence](ROUND11_REPORT.md#L3280) and [proposed errata](ROUND11_REPORT.md#L3327) accompany the proofs. All new paper results await independent audit. There is no unconditional bound on the full genuine negative index or new archive closure.

EE Feedback · The instant lookup took 0.44 s and surfaced the landed R10 and spin corrections at lines 189 and 176.
It returned the Wall 2 hunch paragraph without the actual detector and omitted the IR74b proof. Prefer a matched theorem heading to an empty hunch.
