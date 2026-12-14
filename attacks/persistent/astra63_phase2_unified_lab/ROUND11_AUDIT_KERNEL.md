# R11 · A common lower bound for three signed tests · §§1.54–1.62 · [implication | unchecked | class]

## K0 Pin
Report: attacks/persistent/astra63_phase2_unified_lab/ROUND11_REPORT.md
Commit: d77e807c10e05ba7eac89782bee8d27171128c79
SHA-256: d0b7255e407437647c92e73e43137bf5ee73e6f0a6ef839270ab9c5720287218
Proof span: L 2497-2930

## K1 Centerpiece
L 2759-2762
> **PROVED-FULL [implication | unchecked | class].** In all the conclusions of §1.54 one may replace $R_m$ by
> $$
>                  R_m^+=\frac{S_m^{3/2}}{\log S_m}.                           \tag{179}
> $$

L 2894-2905
> **PROVED-FULL [implication | unchecked | class].** Keep the premises of §1.61 and, for IR74b, the comparison (73). For any fixed $b_1,b_2>0$ take
> $$
>            \epsilon=b_1 l^{-5/4},\qquad P=\lceil b_2 l^{5/4}\rceil,\qquad
>                J_l=1+\frac{\log l}{\log\log l} .                            \tag{186}
> $$
> In every sufficiently long logarithmic block with large lower endpoint, nonmatching forces a common positive mass of prescribed rows where **each** of the following is at least $c R_m^+$, with the same choice of row.
>
> 1. The negative index at (34) and hence at R10 (263), with the stated errors and sufficiently large fixed matrix constant.
> 2. The one-sided reading of §1.7, continuously or with its permitted grid, on a fixed interval, and its first-prime variant (22) with $l^2$ replaced throughout by $1/\epsilon$.
> 3. The number of eigenvalues in (73) below $-c' P/J_l$ for sufficiently small fixed $c'>0$, even on the last-half compression.
>
> Use the selected compact interval in $|t-a|<1/2$ inside the prescribed measurement interval, or choose the matrix centre accordingly. Constants can depend on these choices. In the third test one may replace $c'/J_l$ by any positive $o(1/J_l)$ without knowing $c'$. Thus at this endpoint even the threshold $-P/\log l$ works. The first-prime grid and full IR74b now use $\exp(O(l^{5/4}))$ as a prime cutoff. Only the first test here uses a polynomial cutoff in m. All three vanishing or small-count implications are still conditional on the indicated converse input.

## K2 Dependency rows
| id | anchor | status | first use |
| --- | --- | --- | --- |
| Rows | L 26-35 | FIXED | primitive twists, measure, parity, arcs and match |
| Location | L 41-53 | ASSUMED | top-field ERH for every cyclotomic compositum, positive Brauer majorant |
| Matrix | L 214-223 | IMPORTED@d871562, unchecked | (12) with gamma factors, conductor and all prime powers |
| Signed reading | L 296-305 | PROVED-HERE, unchecked | (18) for net orders including collisions |
| Finite reading | L 353-362 | PROVED-HERE, unchecked | (22) with conductor subtraction and second-mean error |
| Count | L 370-389 | PROVED-HERE, unchecked | (25) for the original interpolation space and the remote tail |
| Interpolation | L 512-547 | PROVED-HERE, unchecked | (34) in coefficient norm, with strict threshold |
| Brox | L 1259-1267 | COMPARISON ASSUMED | (73) with the positive diagonal allowance |
| Wave | L 2506-2514 | IMPORTED@d871562, unchecked | (159) under nonmatching on each fixed subinterval |
| Mass | L 2516-2530 | PROVED-HERE, unchecked | (160), common rows with failures |
| Costs | L 2532-2542 | PROVED-HERE, unchecked | (161), control following adaptive selection |
| Barrier | L 2593-2602 | PROVED-HERE, unchecked | (168), first passage in the independent model |
| Transfer | L 2626-2636 | PROVED-HERE, unchecked | (170) and (171), strict lengths in the character average |
| Partition | L 2673-2684 | PROVED-HERE, unchecked | (173), edge distances and local occupancy |
| Contour | L 2715-2721 | PROVED-HERE, unchecked | (176), payment for a nearby scale failure |
| Localization | L 2763-2776 | PROVED-HERE, unchecked | (180) and (181), unit interval for the total tilt |
| Envelope | L 2811-2829 | PROVED-HERE, unchecked | (182) from (183) including coinciding centres |
| Copies | L 2860-2868 | PROVED-HERE, unchecked | (184) and (185a), injective zero assignment |
| Scalar | L 2873-2889 | R10 INPUT + NEW ARGUMENT, unchecked | (185b) and the direct probe at fixed shifts |
| Local rank | L 2914-2928 | PROVED-HERE, unchecked | (187), synthesis before min–max |
| Controls | L 3280-3308 | COMPUTED, K6 | finite mesh, duplicate copy, rank and grid only |

## K3 Hypotheses & constants
L 2499-2506 fixes a genuine irreducible doublet scalar at infinity, a coprime modulus family and one fixed prescription. Put $l=\log m$, $S_m=\log l$. Both the lower endpoint and block ratio tend to infinity.
L 2506 assumes (159) for each fixed open interval under nonmatching. The fixed positive thresholds and mass can depend on that interval and the prescription. The endpoint needs the additional scalar input below.
L 2741 uses an expectation of a sum of squares on surviving rows. Keep the vanishing discard separate from a fixed exceptional-mass budget. First take that budget small in (180), then its truncation parameter large.
L 2811 invokes §1.8 for (182). Fix the exponent before summing the scales and retain the weights for each fixed divisor. A single limiting square-integrable envelope has to work for all fixed shifts.
L 2870 assumes the negation of the mass bound solely for a contradiction. The same sequence handles each fixed divisor after a bounded change of logarithmic endpoints. Pass jointly to the countable family.
L 2886-2888 uses R10 (198), (202)–(208) and its norm implications. The scalar test cannot be replaced here by just (159).
L 2905-2913 fixes the compact inside the measurement interval, then the component gap constant for both scale factors, then the admissible distance multiplier. No prescriptions shrink with the conductor.
Use $n=\lceil Bl\rceil$ for sufficiently large fixed $B$. At $\Xi=(\log l)^2/\log\log l$ the exact bound in (34) uses $-2e^{-B\Xi}$, leaving $-e^{-B\Xi}$ after Hermitian entry errors at most $e^{-2B\Xi}$.

## K4 Non-vacuity
Satisfier: The standard doublet of the splitting field of $x^3-4x+1$ is irreducible and even. The cubic has no rational root and positive nonsquare discriminant 229. Induction from a nontrivial character of the order-three subgroup gives the dihedral match. Under location (12) is positive semidefinite on these twists. In (184) a pole and a distinct zero at distance $2l^{-5/4}$ admit assignment at $H=2$.
Excluded: The actual virtual input (17) has norm squared two, outside irreducibility. For the same two positions $H=1$ fails. Two pole copies and one zero copy fail even at $H=2$.
Boundary: For $P=17$ and rank $r=2$, $-I_2/34$ has trace $-1/P$ and no eigenvalue strictly below $-1/(rP)$. The trace bound is attained.

## K5 Kill list
1: Check the Taylor degree after two tilts, barriers and the payment for a failure at a different centre. Any loss of strict character length invalidates the transfer.
2: Check the unit-interval estimate for the full tilted sum and passage to one envelope in (185b). Mere bounded second moments allow a concentrating direct probe to pair with itself.
3: Check boundary buffers, disjoint copies, the omitted-order response and the synthesis norm in (187) before charging the full diagonal allowance.
Not claimed: No genuine unmatched example, upper estimate on the full matrix, independent audit of R10, or new Gate C credit. K6 verifies only finite controls.

## K6 Replay
Command: cd attacks/persistent/astra63_phase2_unified_lab/scripts && python3 -B -O -c 'import common_r11,growth_r11;print(common_r11.commitment(growth_r11.run()))'
Expected SHA-256: 1027bc412e06b779df0c6cbf7d0836fb7b77cf8a8f77de1375fc90bcbd8ac4b9
Threshold mutation: In growth_r11.py line 160 change min(eigen) < -F(1, P*r) to min(eigen) <= -F(1, P*r) in memory. The equality case trips the negative control named strictly larger margin.
