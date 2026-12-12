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

**S.** The new verifier recomputed the million-term prefix directly by outward 160-bit integer Horner intervals. Lower endpoints in billionths: total cross 10810219, same largest prime −125035936, same smallest +116508140. Pairs of one semiprime and one 1024-smooth Ω≥3 contribute +205925633. In the saddle shell the only cofactors possible are 1 and 2; their individual energies 408 and 61523 combine with cross 5354. Deleting 2 makes the full cross −116661290, deleting both 2 and 3 gives +283546810. Odd squarefree gives −109802340. Flipping 670 primes starting at 101 gives energy 5530719606 without moving the diagonal 421484286. These are partial observations, not estimates of the full n=12 coefficient. The frozen prime input was copied into the worker root from the sealed data after the first call looked there rather than at the generation shard.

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
