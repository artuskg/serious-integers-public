# Lane 4 · Round 9 · The two-terminal route to the modular plane and the rational abc cutoff

**SURVIVES_DEEP_AUDIT** for the specified paper argument to Adelic A.1(1–3), relative to the inputs below. **Gate C 0/6.** No counterexample to that implication emerged. There is a separate, provable failure of the proposed scalar deduction of the archive constant. Even erasing two growth requirements from the external parameter list leaves an incompatible separation bill.

## 1. LOAD-BEARING PROVED

### 1.1 Scope and custody

[implication | independent_audit | class] I checked the route from the modular line to the plane and the height and separation argument for (1–3). The audit takes as inputs ordinary Strassen comparison for tensors, the cited ordinary spectral geometry including geodesic completion, convexity and Euclidean width, standard CAT(0) and spectral graph facts, and the stated bounded-degree network primitives in the November paper. The ledgers below distinguish the imported results, the arithmetic that needs a fresh argument and optional replacements. A verdict of S means `SURVIVES_DEEP_AUDIT` at that scope. It records an audit of a proof step, never a kernel check. A failure of a stronger substitute appears separately in §4. The initial [four-lane audit](astra63_w20_hostile_audit_openai_math_382_384_0a7d702.md) and [Carbon's two gates](carbon_w20_ultrab_seat2_symq_duality_and_oai_backcatalog.md#L69-L77) motivated the tests.

The source is [openai/math at the exact commit](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). Numbers following a letter are inclusive lines in `preprints/<stem>-December-11-2026/build/main.tex`.

|Key|Stem|Git blob|
|---|---|---|
|T|Arithmetic-tensor-geometry|`0a77d073455e0aad605714aed0fc009598b633a6`|
|H|Adelic-comparison-for-tensors-and-Hodge-filtrations|`c9f3e651efefe398c041b98ee0825b394d040f81`|
|A|The-abc-conjecture|`c6e8f56d4b1fc5666b332365ca69c2824d4130ac`|
|V|Vojtas-conjecture-and-strong-Bombieri-Lang|`4db3eaad8ae5815550a79cc4557238422d28d919`|

N denotes `Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build` at the same commit. All 24 TeX blobs were read from the object database. The SHA-256 of sorted `blob SPACE basename LF` is `e5881452e9f4387007643faf856448299cacb389638d50d1800bf255645fe52f`. The table pins the supporting sources separately so that a rescan can use the correct edition.

|N file|Git blob|Use|
|---|---|---|
|prices.tex|`408773173318cb2dc09b5d288d021c969b7fed76`|ordinary comparison|
|curvature.tex|`9269654e26f361ff7b130ae3adcc8007db719a04`|flat rigidity and rescaling|
|ew.tex|`d01621a9ee40b50e75f67fb29fc972f6affb6eda`|width and copying|
|ports-appendix.tex|`2a796f6fa252feab37f094cf58f37f0d1c5bcabc`|port gap|
|port-graphs.tex|`418a2e0442817bb69cbbd22abbf8b3009624c289`|port graphs|
|compressor.tex|`a5368884147dca2dac0442f715ac8727ed60bd29`|six sites|
|compressor-appendix.tex|`b620f6fd0aa309d4bb79ee3386833265c99819ed`|slots|
|protocol.tex|`b43f29840dd3f5d34a75da4fdfaf49e3a1b63d2d`|protocol bounds|
|two.tex|`38cda4ec6e76bc5d1da8ca0feb6f9fb0930b446f`|two covers and probes|
|compaction.tex|`d507fd728ba34a7b656f7cc62d6d1e3b2e9f489f`|packing|
|exact.tex|`b15103db171da47d6d3292d3d0126d1c8a98b9c8`|exact stable sorting|

The [checker](../checks/astra63_w20_lane4_r9_adelic_a1_and_abc_tower3_check.py#L23-L105) pins the four TeX files, all N blobs, seven external Lean blobs, the 41-file archive `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` and the [exact SI member](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L47) `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af`. No build was used.

### 1.2 The exact terminal estimate and H-Mod1

[theorem | unchecked | class] For integers $E\ge1$, $r=2^E$, $q\ge4E$, $B\ge0$, let $I_r=Z+G+L$ with $2^BZ$ integral, $G\in2^q\mathbb Z^{r\times r}$ and every absolute entry of $L$ at most $2^{-q}$. Then
\[
 \operatorname{rank}Z\ \ge\ \left\lceil\frac{qr}{q+B}\right\rceil .
\]
Indeed $\|L\|_{\rm op}\le r2^{-q}<1$ and $0<|\det(I-L)|\le(1+r2^{-q})^r\le e^{1/4}<2$. In the expansion by rows from $Z$ or $G$, more than $R=\operatorname{rank}Z$ rows from $Z$ kill a term. Every remaining term belongs to $2^{q(r-R)-BR}\mathbb Z$. A positive exponent is impossible. This argument allows arbitrary Smith structure, obliquity, cancellation, and unbounded divisible entries.

Equality occurs when $d\mid r$ and $B=(d-1)q$. Take a direct sum of $d$ by $d$ rank-one blocks $Z_{ij}=2^{q(j-i)}$. Cancel the strict upper parts by $G$ and the strict lower parts by $L$. The smallest nontrivial example is $E=1,q=B=4$, with rows $(1,16),(1/16,1)$. Thus even the identity target admits large losses in ordinary rank. At the terminal comparison T2500–2566 and T5515–5532 the spectral loss on the two points is at most $2\log_2(1+B/q)=O(\log h)$ for $B\le E h^{O(1)}$. This contradicts the strictly linear saving. The induction needs only $k=1$ to obtain the plane used at H757–765. Neither a many-cut obstruction nor T16.4 enters this last contradiction.

[implication | independent_audit | class] In the modular preprocessing (T925–1437, H562–835) the meaning of linear height is **for a fixed outer comparison**. On bounded blocks, after clearing denominators, products of maps have entries bounded by $2^{Cn}$ and common dyadic denominators dividing $2^{Cn}$, with constants enlarged for the scalar, number of sites, and summed internal indices. A product of $n$ fixed finite formats costs $O(n)$ bits even for dense maps. Powers of two in a sum use the maximum denominator exponent. The map height, number of summands, and dimensions must all be charged. To substitute a new comparison, fix the outer accuracy and rate, choose the outer maps and block bound, then choose the inner accuracy above the outer losses. In the reverse order $2^{-cn}2^{cn}=1$ destroys the high error. Coarsening and the multiplicity bounds below are essential to keeping the rate small. At H1304–1501 the construction faces the extra constraint that the suppression was already chosen before learning $C$. The randomized lifts in §1.6 solve that distinct problem.

There are three scales. A blocked comparison uses linear height in its replication variable $n$. The finite alternatives for a wire network of a fixed format and fixed tolerances are chosen before replication. Finally the accelerated *family* of networks at increasing $h$ has the weaker $E h^{O(1)}$ denominator-exponent bound on its cheap tensor. Imposing one absolute linear coefficient in $E$ at that last step would misread T2684–2691. Conversely the proof cannot apply the field preorder alone. Inverting $2^q$ recovers full rank over the rationals even when reduction modulo $2^q$ vanishes. That example separates allowed operations and says nothing by itself about equality of limiting spectra.

### 1.3 Removing two geometric dependencies for the plane

[implication | unchecked | class] Assume the modular completion and rescaling/pointed-limit closure of T Proposition 5.7 (the geometry proposition immediately preceding the flat theorem, identified by label `modular:prop:geometry`) and exclusion of a modular Euclidean square. The following reductions concern the implication **under this exclusion**. They give a shorter route for $k=1$.

**Tree reduction.** Every complete geodesic modular space in question is a real tree. Otherwise take a nontripod triangle and restrict distance from the third vertex to the opposite unit-speed side. This is convex and 1-Lipschitz. If all derivatives at differentiability points are $\pm1$, monotonicity and absolute continuity give a V, including a possible endpoint minimum. Equality in the two triangle inequalities through that minimum makes the triangle a tripod by uniqueness of geodesics. Thus at an interior point the derivative is strictly between $-1$ and $1$. First variation gives angle $0<\alpha<\pi$ between the forward side and the segment to the third vertex. In a blow-up at this point the two limiting rays have cross distances squared $r^2+s^2-2rs\cos\alpha$ for every $r,s\ge0$, by the definition of Alexandrov angle. The comparison angle at the vertex of every such triangle is its actual angle. Flat triangle rigidity gives Euclidean triangles of arbitrarily large inradius, hence a unit square in a modular limit. This contradicts exclusion. Only finitely many distances of the resulting square are needed.

**Port graphs.** For any finite list in a tree choose a median $o$ so each branch has at most half the indices. Send each branch to its own orthogonal ray of radius $r_i=d(x_i,o)$, sending the median to zero. This is nonexpansive. By Cauchy–Schwarz the squared norm of the mean is at most $\frac12\operatorname{avg}r_i^2$. Thus the mean squared pair distance of the images is at least $\operatorname{avg}r_i^2$, while that of the originals is at most $4\operatorname{avg}r_i^2$. Any fixed-degree Hilbert expander supplies a uniform tree gap with at most this factor four loss. No high-dimensional building estimate is needed here.

For completeness take 32 independent permutations on $m$ letters. For size $s\le m/2$ the probability that some subset has at most $32s/16$ outgoing arcs is at most
\[
 [\, e(m/s) 2^{32/2}(s/m)^{15\cdot32/16}\,]^s .
\]
Choose the subset and exceptional arcs, use binary entropy $h_2(1/16)<1/2$, and sample each permutation without replacement. The sum is less than one even using $s/m=1/2$ in the bracket. Symmetrize, apply the scalar Cheeger inequality and, for a loopless graph on twice as many vertices, take the bipartite double of $(I+P)/2$ where $P$ is the symmetric transition matrix. Its positive gap is at least half the old gap by the eigenvalue formula. Multiple labeled edges are harmless. This supplies powers of two and fixed bounded degree, with degree adjustments as in T.

**Probes.** For $k=1$ one can use half-length $M=1$ for the geometric inference in T4279–4361. In an exact ball each column is an oriented segment of length two with midpoint its center. Corresponding ends of a tile have distance at most one. Each center lies on the other segment. Otherwise the two ends of that segment lie in one component of the complement of this center. At least one of its own ends lies outside that component and would be at distance strictly greater than one from its partner. For distinct centers the segments contain the interval between them in the same orientation. Reversal would put a matched pair on opposite outer sides at distance greater than one. Consequently one positive reading $(x_i-1)_+$ is the distance between centers and the opposite reading is zero. If the centers agree both readings vanish.

Data distance now obeys the sum bound by the triangle inequality. Along a chain on which a fixed signed reading stays strictly positive, zero joins identify the full ordered columns. Consecutive displacements have opposite incoming and outgoing directions at the common center, so there is no backtracking. The sum of the readings equals the endpoint distance. The lower bound after the half-decrease test is strictly greater than the unit probe allowance. Compactness on the finitely many bounded ball patterns with the positive threshold fixed transfers both strict tests to small discrepancies, with the slack used in T4290–4359. A freely turning sequence of zero displacements need not admit joint linear coordinates. No such assertion is used by this reduction. The printed proof can retain its large fixed $M$.

### 1.4 A sharp improvement of the six-site substitution

[theorem | unchecked | class] For all CAT(0) spaces, the infimum comparison constant for T3154–3166 with the same two groups of supply edges and group budgets $4/3$ is
\[
 J_*=(4+\sqrt{13})/4 .
\]
This includes optimization over arbitrary nonnegative masses on the listed edges. The lower bound is for the full CAT(0) class. It need not be optimal for trees.

Use effective masses $(x,y,z,1)$ on each of $(AC,AM,CM,DN)$ and $(BC,BN,CN,DM)$, where $0<t<1$,
\[
 h=2/(3-t^2),\qquad x=h(1-t),\quad y=ht,\quad z=1-ht(1-t).
\]
Take $U,V$ at fraction $t$ on $CM,CN$. Squared-distance convexity bounds the effective supply below by $h(AU^2+BV^2)+CM^2+CN^2+DM^2+DN^2$. The quadrilateral inequality bounds the last four terms below by $CD^2+MN^2$. Since $AB\le AU+BV+t MN$ and $2/h+t^2=3$, this pays $AB^2/3+CD^2$. Each group has sum $S=2+h(1-t+t^2)$. Divide its masses by $J=3S/4$ for the required budget. Minimizing gives $t=4-\sqrt{13}$ and the displayed value. Rational $t=2/5$ already gives $(30,20,59,71)/71$ before division, $J=135/71$, and retained energy factor $135/142<31/32$ before the strict rounding allowance.

For sharpness use the Euclidean plane. Set $C=0$, $D=(2\cos\theta,0)$, $M,N=(\cos\theta,\pm\sin\theta)$ and put $A,B$ at angles $\pm(\theta+\pi/3)$ on the unit circle. Every supply edge has length one. The demand is the quadratic form on $(\sin\theta,\cos\theta)$ with matrix
\[
 \begin{pmatrix}1/3&1/\sqrt3\\1/\sqrt3&5\end{pmatrix}.
\]
Its largest eigenvalue is $(8+2\sqrt{13})/3$, attained with positive components. Thus $(8/3)J$ must reach that value. Rational approximants attain the infimum in the limit. This improvement concerns the comparison constant alone. The printed $31/16<2$ already suffices.

### 1.5 T audit register, including tagged permutations and the controller

[implication | independent_audit | class] Each row records the load-bearing inference in its indicated lines, including the adjacent definitions and rounding conventions. The letter T in formulas inside this register also denotes the paper's replication count. Logarithms here are binary. The conclusion being tested is a rational modular **plane**.

|T lines|Verdict|Reconstruction and hostile check|
|---|---|---|
|925–1100|S|Clear a fixed rational presentation first. Substitution into a term is linear in the whole inner output. Control sums and common exponents by §1.2. For the general flattening test, first compare with an invertible cut minor and control the small singular directions. A rational inverse need not be a dyadic map. The direct terminal proof avoids any inverse.|
|1101–1218|S|For an even radix $D$, $D^{(c+1)n}$ is divisible by $2^{cn}$. Rounding maps afterwards preserves the frozen high term. In the separate insertion proof, fractions between $1/(8s)$ and $1/(4s)$ leave slack for the variants. A supply bundle of width $\lceil\rho u+(1-\rho)v\rceil$ transmits the shorter index. Rounding costs at most a factor two in evaluation.|
|1219–1290|S|The finite corner obstruction is uniform by compactness, rescaling, geodesic extension and pointed limits. A limiting flat carries the restricted functionals. The modular line is the base. The plane argument uses only the first induction step.|
|1344–1437|S|The menu is fixed and finite before the large multiplicities. Expand coefficients into signed digit tables and recode the **outputs** of the two corrections. The exponents carry the precision dependence. Structural bounds on free bits cannot be replaced by bounds on all gates of the decoder.|
|2500–2568|S|An equality constraint of width $E$ is a rank $2^E$ identity only after grouping by terminal for $k=1$. The two-site value is $2\log_2\operatorname{rank}$. Apply §1.2.|
|2675–2726|S|Under $k$-flat existence and $(k+1)$-cube exclusion, fix the small power loss, $K$, then $A$. In the paper's admissible dyadic scales $V=2^h$, $T=2^{(\log h)^4}$, $H=h^K$, $P=V/h^A$, $e=TP$, $E=kpT=\Theta(e)$. The ternary program is uniform in its pins. The estimate for the cheap tensor holds separately for every fixed nonrail setting.|
|2727–2764|S|Fix initial, read-after-write, terminal, unused and padding bits to get one trace per accepting history. Sort by address **and time**. The deterministic check adds no guessed multiplicity. The wiring cost includes copying and trivalent decomposition.|
|2765–2819|S|Cut the selected indices at both ends. Bound the sum of *absolute* remaining weights, including all settings, by $2^{bU}$. First discard $j\ge z$ by integrality, and $j<-z-(b+2)U$ at total absolute cost at most $2^{-z-1}$. Equality at the lower endpoint is retained.|
|2820–2865|S|Keep $Z_i+G_i=X_i^{m_i}-L_i$ intact until all excessive low terms have gone. This sum is bounded by two. With $q_*=\max q_i$, $c_L\delta/q_*\ge5b+1$ leaves the other half of the low allowance. Then $c_H\delta/q_*\ge(c_L+M)b+3b+2$ leaves high exponent at least $2bU-z\ge z$ even at the lower endpoint. Choosing one digit per table and charging the choice works. Expanding $G_i$ first fails.|
|2866–2990|S|Graph blocks retain the specified open intervals. Each nonempty padded block obeys $s_i\ge V^{.9}$, total $S\le V^{1.2}$. With $U_0=2^{\lfloor .05\log h\rfloor}$ and $Q=H/U_0$ the messages count shared bits once. The bounds on external path weight and on dictionary keys are separate hypotheses.|
|2991–3078|S|The reduction operates on wire demands. Netting the dual quadratic form on a compact normalized set and allowing strict slack gives finitely many width alternatives. A small multiplicity can be sent directly with bounded loss. Width sums may include correction codes.|
|3079–3128|S|The histogram fixes counts, widths and exponents. The ordered choices inside each class are still summed. Alphabet entropy is paid for by the code. The norm controlled is the sum of squared widths with the prescribed masses. Rounding introduces a bounded additive error per field.|
|3129–3166|S|The metric inequality needs to hold for all modular layouts. The original $31/16$ bound follows from N compressor, Lemma 12.2. Alternatively use §1.4 with the new masses, choosing a rational strict intermediate constant below two.|
|3167–3226|S|With $K_d=2^{2d+1}d$, the $K_d/4$ bundle has exactly the mass of $3K_d/4$ thirds. Splitting $b$ bits into $s$ fields costs at most $b^2/s+s/4$ in squares. The two candidate placements partition the locally free edges. $D^*$ follows its own assignment, even when it serves elsewhere as $C$. Compare **global** energy sums before choosing one common layout. Before slot rounding the factor is $J'_{\rm s}/2$. Choose $\delta_0$ to keep $J'_{\rm s}/(2(1-\delta_0))<1$ after rounding.|
|3227–3307|S|For the port gap the N appendix obtains a strict subadditivity gain from the completed column moves and uses the sparse recurrence with exponent below the arity and the lazy-walk estimate. For this implication §1.3 supplies an independent gap. Fixed degrees give $J_{\rm f}=2\gamma_H d_0/d_H$. Absorb the fixed $d_0+2J'_{\rm f}$ by enough prior shrinks so the block factor is at most $1/4$.|
|3308–3356|S|Take square roots to get $2^{-r}$ after $r$ blocks. The lists per base have bounded multiplicity at fixed $r$. Replace loads by $U+(\ell-U)_+$ before squaring. A slice with a bounded number of lane coordinates fixed has bounded relative density cost, giving the first-moment control.|
|3357–3463|S|Smooth by whole bundles, then average the affine shear on surviving coordinates. Distinct bases need the stated pair marginals, not independence across all blocks. Pick a common shear by the summed bound. Never split a prescribed open interval.|
|3464–3548|S|Use the second moment for the exceptional bases and $f^2\le 2uf+(f-u)_+^2$ for the weighted tails. The maximum load and aggregate cut cost have separate budgets. Fix block count, large structural thresholds and small correction fraction before fixing digit accuracies.|
|3549–3586|S|For $N\le a\log h$, the slack $a<.001$, $\gamma=.002$, $\beta=.05$ keeps rounding, inherited cuts and basic lane overhead smaller than the geometric halving budget. The upper width exponent $.25$ and cut contribution with exponent $-.046$ leave slack after these rounds.|
|3587–3642|S|Truncate in the full contraction, including the external maps, at doubled precision. Sum the before/after tensors on the original free pins. This telescopes, so no discarded error is passed through a later high-norm decoder.|
|3643–3729|S|Headers and interval offsets are charged even on exceptional bases. The aggregate checks use the public totals and local sums. The $h^{.3}$ digit/work packing and metadata saving with exponent $-.148$ fit below the $h^{.8}$ key cap. A uniform table flag must be justified by the actual lane data.|
|3730–3815|S|An accepted address assignment specifies a unique record and padding. Check signed path multiplicity before using the work estimate. Verification of the signed value uses a parity bit. Count nondeterministic buffers, message bits and deterministic lookup work separately.|
|3816–3856|S|Compaction reserves more than $4l$ of $8l$ locations at the relevant step. Stable sorting with the N exact 33–98 construction preserves ties. An arbitrary unstable inverse permutation would change the contraction.|
|3857–3953|S|Stage descriptions leave settings free while topology and capacities are fixed. The exact permutation gate acts on tagged inputs. The marker test rejects duplicate and missing addresses. Cutting it for path counts charges both interfaces.|
|3954–3987|S|With packet length of order $h/\log h$, two adjacent packets cover even the last possible dictionary query since $h^{.8}+O(1)<t$. At high bitonic layers pair packet indices by bit flip. Low layers are internal. Two packed keys fit below $h/4$.|
|3988–4088|S|Identical copies give zero lane displacement for bundled connections. Distinct settings are allowed. $S=Y+O(T)$, $s\ge bP$ and the admissible round count hold after padding. Order the capacities with the stated cyclic allocation, accounting for full uniform block sizes.|
|4089–4198|S|Use the bounded-incidence two-cover subdivision of N two, with the greedy $18(d-1)+1$ bound. A catalyst has two open ends until its identity is restored. Each tile uses the same two columns in all layers. Probes remain within one layer.|
|4199–4278|S|Test precisely those pairs with both ends in a ball. Proposed coordinates are shared, realizing metrics need only be local. A core spanning tree bounds the scale, including the zero case. Bounded overlap makes mean discrepancy Lipschitz. Finite tables with slack suffice, with no computability oracle for an exact optimizer.|
|4279–4319|S|N Lemma 9.5 gives coordinates separately on each bounded path or chain. The $k=1$ proof in §1.3 suffices for the two consequences. When $s<t^8$ the box bound kills excess. Otherwise small signed mass gives the stated estimate for $sf$. At $s=1$ also use $N(T_0+\sqrt{2k}\eta)+\eta<1$.|
|4320–4362|S|Unmarked tiles contribute at most $nN/2$. Partition any $2H_0\lceil\delta l\rceil$ unused tiles of one mark into successive sets and use the sampler at each step. A positive density of disjoint probes remains. Some marked coordinate drops by half, costing at least $W^{-4}/(32knN)>2t^{p_0}/n$ in the **forward** divergence. Distinct starts and coordinates matter.|
|4363–4496|S|For inconsistent local data, strict separation on the bounded normalized set gives a finite menu with slack. Allow a spanning-tree reserve for all probe links. Clip to available demands before installing the local replacements. Disjoint bounded-radius choices give first-order gain dominating the quadratic variation.|
|4497–4576|S|The capped potential has maximizer $x_s(z)$ with $z_i\ge s\nabla_i f(x)\ge s\mu x_i$ even on the faces. Above the cap core routing leaves the potential unchanged. The two optimality inequalities give uniform quadratic error only away from $s=0$.|
|4577–4638|S|Use the half reserve in the forced-probe decrease. Integrate the derivative in $s$ with the cap near zero. The integral of $j$ is $W^{-2}(1+8W\ln2)$. Strict margins permit a fixed mesh and bounded number of rounds before taking large $g$. The resulting length bound includes padding.|
|4639–4669|S|Control guesses a histogram, never each word as public advice. Offsets and canonical invalid-bit rejection make $O(U)$ free bits independent of the precision. Digits at $(c+1)U$ with two separate weighted cutoffs telescope to $cU$. Choose the correction fraction to pay at most $U$ extra length, then choose precision.|
|4670–4694|S|Fix all cell totals, including exponent increments, both corrected widths and cross length, before restoring a product. For $C_{\rm cross}<2MrmN_c-U$ the entropy is $o(U)$ and the saving is at least $U/(2M)$. In the complement the scale-$t$ part is at most $12U$. Equality belongs to that complement.|
|4695–4777|S|Packing with ceilings and active buckets increases the $12U$ allowance through $25U$ to the $100U$ budget. Delay takes scale $l\asymp g^{1-d}$ with $d(C_0+2)+1<(1+\kappa)(1-d)$. Radix passes preserve order. The dummy suffix must be fixed even with the permutation calls removed.|
|4778–4887|S|The volume scale starts with $\lceil D h^{2\kappa}\rceil$ and grows by $8192$ each layer in the normalized recurrence. The inequality $200<512$ gives room for splitting, routing and incomplete blocks. Distribute outstanding calls across cells before the next layer.|
|4888–4987|S|Splice through the old rails and telescope the catalyst debit $-2rmN_c$ with the stated $O(Eq^2/L)$ discrepancy. For the plane step there is no transverse coordinate. Counting a catalyst identity again as available supply would double count the saving.|
|4988–5031|S|Cut all outstanding calls first. Bounded free buffers give $2^{C_1\mathcal W_i}$ paths with $C_1$ independent of precision. Choose $c>C_1+5000$. For $j\ge-2048E-(C_1+2)\mathcal W_i$, $cU_i+j\ge2048E$ and $C_1\mathcal W_i+2048E-cU_i\le-2048E$. Upper cutoff is strict. $O(\log h)$ costs fit in the reduction to $1800E$ and then $1000E$.|
|5032–5101|S|Exact final permutation calls can be realized by switches with fixed valid tags. Beneš routing needs one selected setting, not a sum over all possible routings. Replicate the universal network with the specified SIMD grouping.|
|5102–5169|S|Take $\epsilon<a/10$, then $c$, $K>100c$, $A>10c$ large. The $h^2$ controller program and interpretation fit the bounded RAM trace. Choose the negative dyadic power $\sigma$ only after fixing the accelerator gap.|
|5170–5220|S|The advice, output and step capacities are $e h^{-K+c},e h^{-K+10c},e h^{-K+20c}$. Summing over selectors and the single shared word costs at most $\Delta_k(m+1+\lambda)$ with $\lambda=\sigma e$. Two pinned copies represent one choice. Hence at least $d_*E/2$ remains even after paying the selectors. The allowed shifts cost at most $100E$ bits.|
|5221–5274|S|Interval router preserves terminal signs and both rail endpoints, with a common $Q$-grid. Incomplete bundles get prescribed pins. Selection acts only by a permutation at each grouped terminal for fixed settings.|
|5275–5345|S|The side map sums every valid $(d,\theta)$ including repetitions of identical pins. Recompress one main graph at $z=20E$. Since $2\epsilon<a$, $N$ fits and $\lambda/512<X_*\le\lambda/256$. The exponent window $[-30E,20E)$ discards a low tail at most $2^{-30E+X_*+o(X_*)}$, leaving $19E$ bits.|
|5346–5404|S|Side traces have canonical guesses, initialization and trailing reads. Tiling with the $.4h$ scale and $Q$ padding fits the message allowance. Sort by time for every repeated address. The old selector and descriptor are internal sums, independent of the new public selector.|
|5405–5479|S|The whole message budget fits $\lambda/64$ and the incident allocation fits $\lambda/T$ after balancing. Padding overhead of order $T^2Q$ is negligible against $e$. The two capacity spacings absorb all basic powers. Only copies and checks of instructions use the controller input.|
|5480–5515|S|Supply $u$ to itself as a public bit string after fixing its verifier. This requires copying $h^2$ bits, with no simulation of itself inside that copy. There is exactly one passing side trace per admissible pair and one encoding per actual message assignment. This proves $Z(u)=I+F(u)$, including signs and multiplicities.|
|5516–5532|S|Subtract $F(u)$ and telescope. The remaining high exponent is $20E$, absolute precision at least $18E$ and common denominator exponent at most $E h^{O(1)}$. Apply §1.2 at $q=4E$. The linear contradiction produces the plane.|

The compression and routing claims here are mathematical existence statements with nonuniform finite advice. None of the finite tests implements a controller at the limiting sizes. The independent checks below address the particular algebraic, counting and metric inferences where an incorrect inequality could defeat the argument.

### 1.6 H audit register, including the unnormalized trace

[implication | independent_audit | class] In this register logarithms are natural. The field $K$ is totally imaginary. The target has **one** homogeneous $H$ and, for each $\lambda>0$, translation-invariant laws of local functionals. Every individual inequality is on the support. It is the *expectations* that enter the product inequality. Exchanging those quantifiers would substantially strengthen the theorem.

|H lines|Verdict|Reconstruction and hostile check|
|---|---|---|
|326–364|S|Absolute values extend the usual ones. $n_v=[K_v:\mathbb Q_{v_0}]/[K:\mathbb Q]$. One complex embedding per place, weight $2/[K:\mathbb Q]$. Use Euclidean coefficient norm at infinity and max at finite places. Group legs by point and tag every point of a sum. $\sqrt{2\pi}\mathbb E\max\langle g,x\rangle$ gives length on two points.|
|365–419|S|The geometric scalar has value zero, the local scalar $\lambda\log\lvert c\rvert_v$. For a shared label $D_S(q)$ the geometrical term is $W(S)\log q$ and the archimedean norm adds $(\lambda/2)\log q$. A singleton has width zero. At two points ordinary field rank gives the geometric value. No local homogeneity under dilation is required. Clause (4) lies outside the requested verdict.|
|420–474|S|Outside a finite set the terms of the product inequality are nonpositive by integrality. A uniform lower bound on all enlarged partial sums gives convergence. Subtract this inequality from the norm sum to obtain the expected-gap bound.|
|475–503|S|The proof cites T8.1 and T16.4 as related arguments. Its own field trace uses a single extension of **each chosen embedding** of $K$, not T16.4's scalar $1/e_\iota$.|
|504–561|S|Use the dummy point for a singleton in the exact semiring. Strict comparison is ordinary over the field. The quoted geodesic and width rules are used with the factor $\ln 2$ converting the spectral values. Wire distances themselves keep their metric scale.|
|562–611|S|For every seed bound and partition the maps are from a finite list, the blocks coarsen the seeds, and the constants are uniform for fixed test parameters. Clear denominators into the scalar. Simultaneous archimedean rounding in $2^{-an}\mathcal O_K$ has bounded lattice constant for fixed $K$. This alters only the low error after the high one is fixed.|
|612–642|S|Outer blocks are the next seed partition. Choosing the inner accuracy last pays all denominators and dimensions. Bounded but crossing blocks would fail. If the supplier vanishes, a difference that is integral and small at all archimedean places vanishes by the norm. Arbitrary accuracy then excludes a nonzero target.|
|643–666|S|Batch into lengths $[d,3d]$. There are at most $(3d+1)^{n/d}$ count patterns. Within a pattern apply the comparison on the selected positions and restore full seed groups using tags. For $j<\theta n$ the exact expansion has at most $r^j$ terms. Choose $d$ large then $\theta$ and the rate small.|
|667–684|S|Extend the primitive element $1$ to a lattice basis. Project the **output** to its first rational coordinate. This preserves divisibility and loses a fixed archimedean constant. Group blocks per point before expanding in that basis, so only a constant number of terms are required. Projecting the factors separately would not preserve products.|
|685–728|S|The integer order and upper and lower bounds by direct sums of units allow Strassen comparison. To absorb $l_j$ with $\log l_j=o(j)$ fix $j$ first. Batch equal-sized seeds, keeping each seed in a block of the comparison on the grouped positions. Bounded leftovers admit exact fixed lists.|
|729–756|S|Extension of the rational point follows from order preservation and separation of the compact restricted spectrum. Differences of log evaluations after rational scaling give a lattice under limits by large direct sums approximating maxima. A missing rational point would contradict comparison by a strict separator.|
|757–780|S|Lift the T plane on each finite union of lists. Compactness imposes all consistency conditions at once. For midpoint adjunction the comparison uses finite tests including both new wires with equal exponents on the target.|
|781–814|S|Variants drop or double one exponent. The multiplicity ratio lies strictly between $1/(8s)$ and $1/(4s)$. The amplified violation beats $8s$. After contraction at the extra point, transmit the shorter index of each block matrix using $\lceil(u+v)/2\rceil$ wires. The factor of at most two from rounding still leaves a strict reversed inequality after summing the $2s$ variants.|
|815–835|S|Insert all finite-stage midpoints, use joint convexity for their Lipschitz estimate, then complete. Shrinking toward coincidence gives a decreasing limit of normalized values. Compactness and the chain lower bound give a minimal homogeneous member. Shrinking any dominated plane gives this member, sandwiched beneath the original dominated plane. This proves the stronger minimality actually used.|
|836–878|S|The height lemma excludes simultaneous decompositions at an unbounded sequence of powers for a fixed negative weighted sum and fixed gap. Rational placement perturbation costs $O(m)$ times its size uniformly in the decompositions. For $2\eta=-\sum n_v a_v/\sum n_v$ on $\Sigma$, the vector $-m(a_v+2\eta)$ is in the unit hyperplane. Approximation costs $O(1)$.|
|879–918|S|Choose rational $\alpha>0$ before fixing the large offending $m$. Small fractions of bad pieces cost at most $-100$ in average log norm. Large fractions save $100W_*$ in value, even paying for the two-term decomposition. Vanishing terms can be removed. The two estimates need different extension quantifiers.|
|919–991|S|The retained mesh includes interior points. Coincident hidden points remain separate until contraction. There are $(1+o(1))J^2$ tiles, $O(J^{3/2})$ labels and only $O(J)$ labels on the boundary. The retained log dimensions are linear in $J$.|
|992–1035|S|Use boxes inside a compact subsquare and a fixed small $\delta$ before taking large $J$. Cancellation on translated boxes leaves area $O(1/J)$, so multiplying the uniform $o(1)$ distance errors by $J$ after integration is safe. An unsmoothed pointwise differentiation of those errors would fail.|
|1036–1065|S|The common interpolation time $1/(J\delta)$ allows joint convexity. Squared displacement after multiplying by $J^2$ has limiting upper bound $\lvert w\rvert^2-2\lvert w\rvert^2+\lvert w\rvert^2=0$ in mean. Handle zero offsets separately. Countably many tests over $K$ at rational positions allow a diagonal modular limit. A persistent deficit contradicts minimality.|
|1066–1103|S|A fixed smoothing radius precedes the mesh limit. Couple the common part by identity and radial residual by reflection. Mean displacement is exactly the separation of centers. The residual density is $O(\lvert h\rvert)$, making the integrated error $o(\lvert h\rvert)$ even at microscopic offsets.|
|1104–1124|S|For the upper estimate choose one ordinary extension per boundary functional near the reference. Keep the image inside by the prescribed contraction and then let its scale approach one at fixed label weight. Both endpoint ties and scaffold widths are charged.|
|1125–1173|S|For the lower estimate take arbitrary modular extensions. Mean excess on rows and columns goes to zero. The diameter of a selected piece contributes $O(J^{-1/2})$ in mean. The two limiting anchor geodesics intersect only at the reference point. The excess bound gives uniform integrability. Jensen uses the **same shift** on a whole tile. Cell weight at most $J^{-2}$ gives the required $J^{-1}$ after scaling.|
|1174–1231|S|Classify by the sum of $i-\alpha l$ over all tile factors and chunks. There is no minimum fraction on each chunk. Use the favorable ordinary extension only after closing hidden legs. The type entropy costs at most $W_*l\ln2/J$ per factor. The coarse bound outside the neighborhood comes from boundary log dimension.|
|1232–1259|S|Approximate differences against a common $C$ and denominator $m_0$. At the reference the margins $N-2,N-5$ withstand errors $1/4$. Outside the neighborhood $C$ alone pays for $D$ while $Y$ beats the coarse ceiling. In the collapsed case the target value vanishes. Thus $D^J\preceq R$ but $H(Y)<H(D)$.|
|1260–1285|S|Rational $\alpha$ gives a rational polyhedral cone and a finitely generated monoid of counts. Each nonzero generator has a strict ordinary comparison everywhere. Batch fixed powers and absorb bounded remainders. Whole chunks may be nonconsecutive, and the finite lists have denominator costs exponential in total length.|
|1286–1303|S|Negative total weight is partition-independent. Entropy costs at most $\ln2$ per tile against the $-100$ norm term. Scaffold and boundary are lower order. Hence $F_v(\mathcal F_v)\le e^{-10J^2n}$, uniformly in the partition.|
|1304–1341|S|Fix $c,\epsilon$, then $h=(c+4)J$, $\tau=\epsilon/100$ and $J$ large relative to the fixed boundary dimensions and accuracy coefficient. After the seed bound, choose the $2h$ test. Absorb an integral clearing factor into the scalar. No small bound on the resulting map-height constant has been assumed.|
|1342–1375|S|Group into $l\in[d,3d]$ and bound entries by $e^{Cl}$ with $C$ independent of $d$. Choose $\theta,\delta$ small, then $B'$ large, then $([L:K]-1)\delta>B'$, then $d$, then $n$. The prescribed logs have positive mean. Subtract it, approximate by the unit lattice and multiply a fixed integral basis by that unit. Independent unbiased floor/ceiling rounding in real coordinates gives the required mean zero at the other lifts and small deterministic error at the distinguished ones.|
|1376–1401|S|One error on a fixed chunk would be too large. Retain the differences up to total length $\theta n$, then expand each such difference back into two products. At most $3^{n/d}$ terms. The tail gains $e^{-B'\theta n}$ against $e^{O(n)}$ independent of $B',d$. The scalar is lifted at full length $n$.|
|1402–1428|S|Contract the unlifted chunks first, at cost $e^{C'\theta n}$. At any one remaining embedding different input multi-indices use an independent centered entry. The RMS is bounded by $e^{-10J^2 n+C'\theta n+(s+1)\delta n}$. Use the triangle inequality between expanded terms, then a union bound over $\le e^{J^2n/100}$ output entries and a **fixed** extension degree. The simultaneous $e^{-3J^2n}$ bound follows.|
|1429–1446|S|Form $U=\operatorname{Tr}_{L/K}P'$ without division. Integral maps preserve the finite accuracy including at ramified dyadic places, since a sum of conjugates is nonexpanding for the extending absolute values. The distinguished contribution is counted once over the chosen embedding. Thus $U=P+A_v+O(2^{-hn})$.|
|1447–1464|S|At most $(3d+1)^a$ choices per chunk for fixed $a$, and basis factors cost $[L:K]^{sn/d}$. Both fit the rate by choosing $d$ last. Expand the maps into a fixed $K$-basis before taking the trace on coefficients. Simulation coarsens whole chunks and keeps all seeds.|
|1465–1485|S|For the finite simulations use one CRT target per scalar, zero at the other specified primes. After clearing denominators impose integrality at every additional divisor as well. The common modulus divides a fixed integer to power $O(n)$, so representatives have exponential archimedean size. Then $U-V$ is integral everywhere and belongs to $2^{hn}\mathcal O_K$.|
|1486–1501|S|Only now round $V-A_v$ at all infinite places with the high part frozen. Since $P=(U-V)+V-A_v+O(2^{-hn})$, the slack to $(c+1)J$ pays for all errors. The fixed multiplicities and the $\tau$ rates fit $\epsilon$. This contradicts $H(Y)<H(D)$.|
|1502–1563|S|The ordinary-sum parameter for the envelope is initially $W+\lambda$. Power subadditivity and norm extraction bound it on both sides. Type grouping of a fixed near-minimizer, then a diagonal limit, gives $e^{o(n)}$ terms. Operator norm inheritance is stable under tensoring with identities in these norms.|
|1564–1612|S|On the positive exponent orthant use extraction of a nonzero entry to bound negative derivatives and product subadditivity for positive ones. Extend rational powers by Lipschitz continuity. The inheritance inequalities allow mixed products because they include arbitrary extra legs.|
|1613–1654|S|Differentiate the entropy upper bound at an interior differentiability point. The resulting coordinates satisfy the ordinary soft sum, product and inheritance constraints. Euler homogeneity and bounded gradients give attainment on approaching a ray. Compactness handles all finite constraints, without a single maximizing functional for all rays.|
|1655–1682|S|Split short decompositions at $H(T)-2\delta$ per power. The cheap sum absorbs $o(1)$ entropy per copy and the other sum has the required norm bound. A negative weighted sum contradicts the height lemma. This proves an envelope inequality only.|
|1683–1755|S|For each label the sweep defines a binary code with one realization per input. The two projected dimensions bound the rank from below after quotienting one-sided words. Highest versus lowest ports count exactly straddling copies. Integration with $\sqrt{\pi/2}$ gives the claimed width. See §1.7 for a separate proof avoiding T Appendix A.|
|1756–1784|S|Independent signs kill unequal internal assignments, flips average diagonal terms. A check contributes $2^{\lvert S\rvert-1-b}$ to **squared** norm. The relative boundary is negligible for fixed labels. Take powers before enlarging the box, use Markov and a union bound over subexponentially many terms, then divide by box volume. The sum of infinite weights is one.|
|1785–1816|S|Unite the finite place sets since omitted contributions are nonpositive. For integer multiplicities maximize the product separately at each included place. Pass to real weights by support-function continuity. Compact convex separation gives simultaneous measures. The binary label saturates the sum of upper bounds, hence each support value, and adjacent binary powers squeeze all alphabet sizes.|
|1817–1839|S|Word tags at every data point implement the same type permutation locally. Project onto a single type for the lower bound, pay polynomially many types for the upper. The multinomial limit gives $W$ at finite places and $W+\lambda/2$ at infinity, including the zero-width case.|
|1840–1874|S|Use Hölder control of $\exp(P_v/w)$ to extend to completions. For fixed support $S'$ the ordinary sum at finite places follows by addition at norm one. At infinity weight each local addition by $\sqrt{p_i}$ and optimize. The resulting parameter is $W(S')+(\lvert S'\rvert+1)\lambda/2$. This removes dependence on larger ambient sets.|
|1875–1892|S|Compactness on coordinate ranges and support constraints gives laws on the plane. Uniform approximation permits evaluation on completed tensors. Average over boxes of powers of finitely many translations and take a common fixed point. Stationarity belongs to the distribution.|
|1893–1906|S|Use $dn+1$ roots of unity for a degree-$d$ disk raised to power $n$. Scalar and sum costs are $O(\log(n+1))$. Polynomial approximation and holomorphic exponential shifts give harmonic comparison, with upper semicontinuity at zeros. This proves the plurisubharmonic assertion.|

In particular the archimedean part of H-Mod1 cannot be checked by treating the input supremum norm as an invariant of arbitrary coordinate changes. The mean-zero contraction uses exactly the Frobenius norm. The finite argument needs integrality over the whole ring of integers, including auxiliary denominator primes. These are different protections.

### 1.7 Independent proof of the shared-label equality in H1683–1784

[implication | unchecked | class] The full abelian-code cut formula is unnecessary for the particular parity network in H. Assume the ordinary spectral laws, homogeneous convex placement dependence and the common-label copying inequality. Here is a direct lower bound, including missing ports.

For one shared label on $S$ with $M$ copies, let $b$ be the number of external binary legs and $a$ the number of parity checks. For any generic direction $g$ use the maximizing kind as output at every check. In decreasing order of projected heights a copy is fixed at its highest port and used only at strictly lower ports. Exactly $M$ checks output internal ports. The free incoming external bits number $d=b-(a-M)$. They determine the entire external word and occur among its coordinates, so the indicator of the resulting binary code $\mathcal C$ has $2^d$ terms of multiplicity one. The solution after flips is an affine translate, and any sign is an affine character of the incoming bits. Local flips and signs undo this on the total tensor.

Write $x_j$ for the location of an external bit. Choose a centrally symmetric full-dimensional polygon $Z$ whose vertex normal cones refine the fan of maximizing kinds. For instance sum segments $[-v,v]$ for the nonzero differences of points of $S$ and two spanning vectors. Dilate so $h_Z(g)>\max_j|\langle g,x_j\rangle|$ for nonzero $g$, where $h_Z$ is its support function. Let $V$ denote the vertex set. At all locations $x_j+t v$ for $v\in V$ put copies of the respective bits of the *same* codeword. This tensor has value at most
\[
 H(\mathcal C)+tW(Z)d\ln2 .
\]
Indeed subadditivity in the vector of placements follows by convexity and homogeneity. At placement $x_j$ the replicas are local duplicates, equivalent by restriction in both directions. At placement $tv$ every vertex carries a full codeword, giving the diagonal with alphabet $2^d$. Here $W(Z)=W(V)$.

For each vertex $v$ append the incoming bits of its cone at $(t+1)v$, using for bit $j$ the common-label set $x_j+tV$. The incremental bound for that bit is
\[
 \big(W((x_j+tV)\cup\{(t+1)v\})-tW(Z)\big)\ln2 .
\]
Copying that bit to other vertices in earlier steps causes no problem, since the original set remains a set of identical indices. The new bits at each vertex determine the word, so one can produce the whole diagonal there by local maps and sum out the old indices. Its value is $(t+1)W(Z)d\ln2$. The displayed width increment divided by $\sqrt{2\pi}$ is the expectation of
\[
 \big(\langle g,v-x_j\rangle-t(h_Z(g)-\langle g,v\rangle)\big)_+ .
\]
Except on null walls it tends to $h_Z(g)-\langle g,x_j\rangle$ on the cone of $v$ and zero elsewhere. The positive part is bounded by a constant times $\|g\|$. Canceling the $dW(Z)$ term by dominated convergence gives
\[
 H(\mathcal C)\ge \sqrt{2\pi}\ln2\ \mathbb E_g
          \sum_{j\ {\rm incoming\ external\ for}\ g}\langle g,x_j\rangle .
\]
All inputs of a check contribute $|S|-1$ times its location. Subtract the internal inputs, namely all ports of all copies except the maximizing port of each copy. The terms linear in $g$ have mean zero. The remaining maximum gives $MW(S)\ln2$. Restriction from the original labels gives equality. A singleton contributes zero, including when the code has no free input.

For the copying inequality itself N ew 47–112 uses an ordinary spectral argument. For an alphabet $q$ at $r\ge2$ sites, extract $g=h+\sum_{j=2}^r v_j-(r-1)v_1$ using $2r(q-1)+1$ interpolation nodes. On this support $(g-h)^2$ is a sum of local weights by substitution in its mixed term. After retaining its zero weight, $\sum_{j=2}^r v_j^2-(r-1)v_1^2=\sum_{j=2}^r(v_j-v_1)^2$ is a second local filter. The extra free diagonal on the old sites gives the subtraction of the old width. Apply to $q^m$ and divide by $m$ to remove fixed interpolation overhead. A single old site uses a wire. This uses ordinary closure of spectral values under degeneration. It is invoked **after** obtaining the plane.

The factor in the second moment at H1763–1779 is instead computed on a summand before the parity checks. Sign averaging kills distinct internal assignments, and for $b_a$ internal ports a check contributes $2^{|S|-1-b_a}$ after summing over its external bits. The product has exponent $-M+o(M)$ per label, including a singleton. Substituting the code dimension $d$ for that exponent, or taking the expectation of an unsquared norm as the squared one, loses the argument.

### 1.8 Carbon H-Mod2 and a selected-place version of T16.4

[implication | independent_audit | class] The **printed** T5931–5957 asks for certificates at all embeddings. The trace proof uses their spectral bounds only at T5999–6024, on selected places. At T5989–5997 and T6046–6065 it uses the size at every other embedding. H490–499 explicitly distinguishes this construction from H's own trace. Hence an all-conjugate *certificate* is sufficient for that result but is not a universal logical prerequisite for the Adelic plane or the trace. See [KC-OAI-1](carbon_w20_ultrab_seat2_symq_duality_and_oai_backcatalog.md#L139). The distinction between uniform size and uniform **polynomial-family** value is decisive.

[implication | unchecked | class] Assume T's two-error geometric bound for products of diagonals (T234–266 and T5535–5555). Use T5596–5609, 5676–5705 and 5826–5849 with binary logs. More explicitly, let $J\to\infty$, $P$ superpolynomial with $\log P\le\operatorname{poly}(J)$, $X$ a nonempty product of shared labels on $S$ with $1\le\Delta(S)\le3$, $w=\mathcal P(X)$ and $\log D_X\le\operatorname{poly}(J)$ for the number $D_X$ of entries. Allow $K$ to vary with $\log [K:\mathbb Q]$ and log root discriminant polynomially bounded. For a $K$-tensor $T$ of the same format keep
\[
 \max_{v\mid\infty}\log^+\max_i|T_i|_v+
 \sum_{v\nmid\infty}d_v\log^+\max_i|T_i|_v\le H,\qquad
 P\le H\le 2^{\operatorname{poly}(J)}.
\]
The finite sum is the joint denominator cost. Put $g=o(1)$ at least inverse polynomial, $1\le u\le\operatorname{poly}(J)$,
\[
 \ell=\log_2(1/g),\qquad a=\frac{g}{4096(u+\ell)},\qquad q=\lfloor P^{1/10}\rfloor .
\]
Then the following requirements are incompatible along any unbounded sequence.

* At one embedding $\iota$ either $\|\iota(T)-X\|_F\le 2^{-P^{1/5}}$, or there is an integer $Y\equiv X\bmod 2^q$ with $\|Y\|_F\le2^{H_0}$, $P\le H_0\le H$, and $\|\iota(T)-Y\|_F\le2^{-4H_0/a}$. In the latter case require a certificate of bound $w+u$ for $Y$.
* At a collection of other archimedean places of weight $\rho>0$ require certificates of bound $w+u$ for $\sigma(T)$ **only there**, and approximations $V$ within $2^{-Q}$ with certificates of bound $w-g$. Require $Q\le2^{\operatorname{poly}(J)}$ and $\rho Q\ge24H/a$. Conjugate the same integer polynomials at the paired complex embedding.
* Every certificate is an integer polynomial family satisfying its bound at **all complex parameter assignments**, with the uniform polynomial degree and logarithmic coefficient bounds and the given-assignment parameter size of T5692–5705.

**Proof.** For each fixed positive integer $B$ take $t=\lceil J^B\rceil$, $k=\lfloor at\rfloor$. Use $U=T^{\otimes t}$ and $Y=X$ in the direct case. At $\iota$ the telescoping bound $t(\|X\|_F+1)^{t-1}2^{-P^{1/5}}$ is superpolynomially small. In the other case retain through degree $k$ in $(T+z(Y-T))^{\otimes t}$ at $z=1$. More than $at$ errors occur in each discarded term, so the norm of the discarded sum at $\iota$ is at most $2^{t+t(H_0+1)-4tH_0}$. At all embeddings $\|\sigma(U)\|_F\le2^{2tH}$ for large $J$ by the format and size bounds. The finite denominator term is at most $tH$ by integrality of $Y$ and ultrametricity.

At each selected embedding leave $Y-\sigma(T)$ intact, expand the other factors as $V+E$, and keep at most $k$ occurrences of $E$. The error is at most $2^{3tH-atQ}$ by the $3^t$ choice bound. Expand the retained differences back into signed terms. At most $2k$ factors need the expensive bound. Each product costs at most $t(w-g)+2at(u+g)\le t(w-g/2)$. The binary log count is at most
\[
 2at(1+\log_2(e/a))\le tg/100 .
\]
Indeed for $\ell\ge2$, writing $D=u+\ell$, the parenthesis is at most $15+\ell+\log_2 D$ and $2(15+\ell+\log_2 D)\le4096D/100$. The binomial bound includes $k=0$.

Use the multiplier in $2^q$ times the joint denominator ideal of $U$. Give the selected places radius $2^{atQ/3}$ centered at zero. All other archimedean radii are $2^{-4tH}$, centered at zero except for $1/e_\iota$ at the distinguished place of degree $e_\iota=1$ or $2$. The weighted binary log sum is at least
\[
 -q-5tH+\rho atQ/3\ \ge\ -q+3tH .
\]
This exceeds $\log_2(r|\operatorname{disc}K|^{1/r})$ for $r=[K:\mathbb Q]$. In T5859–5918 the dual of the ideal lattice is the conjugate inverse ideal times the codifferent. The $\sqrt2$ on both real coordinates of a complex pair gives the trace pairing. Scaling and AM–GM give dual minimum at least $\sqrt r\,2^{\sum d_v r_v}/|\operatorname{disc}K|^{1/r}$ for log radii $r_v$. Euclidean transference gives covering radius at most $r/(2\lambda_1^*)$. This checks the discriminant sign and the complex factor even at ramified primes.

Take the **unnormalized** trace of $\xi U$ and subtract $Y^{\otimes t}-X^{\otimes t}$ from that divisible output. At a selected embedding the amplified tail has norm at most $2^{3tH-2atQ/3}\le2^{-13tH}$. At each suppressed embedding the entire contribution costs at most $2^{-2tH}$. The distinguished conjugate pair contributes the real target once. Summing over $r$ embeddings preserves superpolynomial smallness. This is T5721–5743 with log term count at most $tg/100+\log_2 r$, and scalar log heights bounded by a fixed polynomial in $1+t$ times $2^{\operatorname{poly}(J)}$. No value bound was used on a suppressed conjugate.

For clarity, the obstruction in T5744–5824 requires uniformity in the **outer** exponent $B$. Pair conjugates with halved scalars as variables. Round to $s=\lceil2^{J^C}\rceil$ fractional digits with fixed $C$ independent of $B$. For each fixed $B$ this dominates the polynomial products of the degrees and log heights when $C$ exceeds the polynomial exponent in the latter's exponential part. Use one common radix variable for signed Gaussian digits. Coefficient tensors are integral by conjugate symmetry, with logs bounded by a polynomial in $J,t$ since the digit $\ell^1$ bound is $O(s)$ per variable. Discard exponents below $-\lceil P^{1/20}\rceil$. The tail is negligible and the new denominator exponent is $o(q)$ with superpolynomial ratio saving. Interpolate the truncated evaluation by at most $2ds+1$ nonzero evaluations of the whole family of Laurent degrees in $[-ds,ds]$. This is precisely where a bound at a single parameter assignment would fail. The upper bound is $tw-47tg/100+\operatorname{poly}(J)+O(\log t)$ after paying width at most three. In the lower bound the two error fractions are superpolynomially small even multiplied by $3t\log D_X$, giving $tw-O(1)$. Now choose $B$ large. This contradiction proves the transfer.

For $u=1$, $24/a=O(\log(1/g)/g)=o(g^{-4})$, and the congruence precision factor $4/a$ improves likewise. Alternatively $u=1+3\log_2 D_X$ buys automatic expensive certificates by giving each entry its own variable and bounding ordinary rank by the entry count. The prescribed assignments obey the size bound. This removes even the selected expensive-certificate construction at a corresponding precision cost. It does **not** remove the certificates on the good approximants or the all-place size estimate. None of these modifications is needed for H1304–1501.

### 1.9 The rational abc constant, with an exact two-bin bound

[implication | independent_audit | class] Let $T_0(x)=x$, $T_{j+1}(x)=2^{T_j(x)}$. For the [unmodified archive](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L47) take any $n\ge0$, $N=n+2$, $x=12n+90$, $K_{\rm SI}=T_3(x)$. For positive coprime $a,b$ with $a+b=c$ put $H=\ln c$, $R=\ln\operatorname{rad}(abc)$. The radical is the product of distinct prime factors of the natural number. The exact goal and the deficit variable are
\[
 H-\frac{N}{N-1}R\le\ln K_{\rm SI},\qquad
 \beta=1-R/H,\qquad H-\frac N{N-1}R=\frac{N\beta-1}{N-1}H .
\]
The coefficient uses the archive exponent increment $1/(n+1)$. In particular $H>0$ and only $\beta>1/N$ matters. All logarithms in this subsection are natural unless subscripted.

|Source lines|Verdict at the constant-comparison step|What is paid|
|---|---|---|
|A4962–4999|S|At one target the previous stack need not exist. The proof replaces it by many auxiliary primes with probe differences and congruent transports. A bound on the increment cannot be imported from the averaging argument with a prescribed target.|
|A5000–5036|S|On $\mathbb P^1$, $dt/(t(t-1))$ has exactly the two finite simple poles, so adding the three marks gives $[\infty]$. At $[a:c]$ the field discriminant term is zero. Reduction meets the three disjoint sections at precisely the primes of $a,b,c$, including 2. Tolerance $\epsilon/(1+\epsilon)$ yields intercept $(1+\epsilon)C$. An affine rational exception has denominator dividing a nonzero leading coefficient after clearing denominators. The integer bound using $3^{\lceil(1+\epsilon)C\rceil}$ is computable, with no comparison to $K_{\rm SI}$ supplied by computability.|
|A5037–5073|S|At $\epsilon=1/(n+1)$ V gives the maximum with $T_6(10^{15}N)$. Passing to a product is safe. The second application at $\epsilon/2$ is needed for the **least** multiplier search because the benchmark $(1,1,2)$ has ratio $2^{-\epsilon}$. It is unnecessary for SI.|
|V7888–7941|S|The explicit choices are $s=2^{10^{10}N}$, $A=s^6$, $L=2^{2^{s^2}}$, $B=2^{2^{s^4}}$, $K=2^{B^5}$, $Q=K^2$, $n_{\rm ch}=K^{20}$, $X=n_{\rm ch}B$. These require $H>2^{X^3}$ in the displayed proof. $B^6<T_3(10^{15}N)$ and $X^3<T_4(10^{15}N)$ explain the six levels on $c$.|
|V7942–7976|S|Use $E=1000N$, $j=\max(1,\lfloor v/E\rfloor)$, $e=\lfloor v/j\rfloor$. The loss $v-1-j(e-1)$ is remainder plus $j-1$, zero at $j=1$ and below $2v/E$ otherwise. The three contacts cost at most $6/E$, scaling adds $2/E$. The proportional and rounding losses $9/E+3/A+3/E$ still leave $1/(2N)$.|
|V7977–8015|S relative to the Witt and elimination estimates|The count is for all powers together in each of three systems. $s$ exceeds $2^{\lceil10^6 E\rceil}$ and $T_0=2A$ meets the degree floor. The iterated elimination allowance is already in $L$. No new proof of the Witt count is asserted here.|
|V8016–8065|S|The scalar $\mu$ avoids each bounded relation since some homogeneous part at the primitive direction is nonzero by the rational root bound. There are at most $L(3e^{4L^{-10}H})^{L^2}$ forbidden scalars. The modulus exceeds all tested values. The dual minimum argument supplies independent rows before choosing large $p$, with $f_{\rm lab}\le1+K L^{21}\le K^2$.|
|V8066–8111|S relative to the agreeing-jet construction|The degree ceiling and energy ceiling differ. In degree the losses $L^3$ and $2L+2$ fit respectively into $K(1-L^{-20})$ and $K(L^{-10}-L^{-20})$. In energy $2L^2<L^{100}$. This checks the numerical slack assuming the quoted substitutions.|
|V8112–8179|S|Here $C=L^{100}$, $H_{\rm obs}=(C+1)H$, $\rho=\zeta=L^{-200}$. The bounds of V2794–2811 are sufficient thresholds. $B>M_{\rm thr}^{1000}$ follows from $2^{s^4}>1000s^{10}2^{s^2}$. The probe degree debit $2\rho C$ fits below $\delta/2$ for $\delta=L^{-20}$. The residual saving covers $3\rho D_0+2/K+(C+1)\zeta$.|
|V8180–8227|S|At least $\lceil e^{901X}\rceil$ distinct eligible primes are requested. Excluding divisors of the $g_\nu$ costs at most $3e^{400X}$. CRT lifts grow by $D\mapsto2D+s$ for at most $6E$ groups. $K^{20}<e^{9X}$ and $K^{30}<e^{249X}$ absorb the two helper height costs.|

**An elementary floor independent of the prime theorem.** Even replacing Bertrand by the best possible count of distinct *integers*, the printed helper choice forces
\[
 e^{901X}\le \exp(e^{-399X}H_{\rm obs}),\qquad
 H\ge\frac{901X}{C+1}\exp(399X).
\]
Here $C+1<B$ and $X=n_{\rm ch}B$. Thus this particular list itself forces exponential height in $X$. The earlier sufficient recipe $M_{\rm thr}\ge(2U_s)^s$, $B>M_{\rm thr}^{1000}$, $k>2^{B^4}$ and $n_{\rm ch}>k$ cannot be retained with just a cosmetic change of the last cutoff. This floor applies to the prescribed helpers. It is not a lower bound for all possible proof architectures.

**External Lean normalization.** Under `lean/OAI/NumberTheory/ABC/` at the pinned commit, `Effective/Statement.lean` 28–49 sets $\eta=\delta/(1+2\delta)$, $s=2^{\lceil64000/\eta\rceil}$, $k=2^{s^{50}}$, height threshold $2^{k^3}$ and multiplier $3^{2^{k^3}}$. Here $\delta=1/(n+1)$ gives $\eta=1/(n+3)<1/2$, also at $n=0$. This is four exponentiations. The larger six-level TeX expression is not intrinsic to that later formulation. To tighten further, use the local contradiction in `Effective/Rational/Deduction.lean` 103–148 directly, before its public cutoff. It uses `Line.Nonvanishing` and `Criterion` to exclude an inhabitant of `Case`. The following calculation is conditional only on that exclusion for the triple under consideration.

[theorem | unchecked | class] **Exact parameter floor.** For $0<\beta\le1$, put
\[
 s_\beta=\lceil e^{4000/\beta}\rceil,\qquad
 k(s)=2^{\lceil s^{300}/\ln2\rceil},\qquad
 F(s)=\exp(1000\,k(s)^{10000}).
\]
For a triple with this deficit, a choice of the fields in `Effective/Rational/Case.lean` 21–31 and `Effective/Params.lean` 14–35 exists if and only if $H\ge F(s_\beta)$. This is an equivalence of the scalar conditions on a given triple, before using the contradiction.

Indeed $\epsilon\le\beta/100$, $40\le\epsilon\ln s$, $s\ge10^{10}$, the power-of-two restriction on $k\ge\exp(s^{300})$, $X\ge\exp(k^{10000})$, $H=X^{1000}$ imply the floor. Conversely take $\epsilon=\beta/100$, $s=s_\beta$, $k=k(s)$, $X=H^{1/1000}$, $q=s^3\lceil H^3\rceil$, $T=k^6\lceil H^3\rceil$. Then $H\ge 2s^3$ gives $H^3\le q\le H^4$, and the real equality $T=k^6q/s^3$ holds with integer $T$. This handles both ceilings, the strict positivity conditions and $\epsilon\le1/100$.

[implication | unchecked | class] **The exact envelope of the scalar method needs only two bins.** Suppose the above Case is impossible. Put $E_*=e^{4000N}$, $m=\lceil E_*\rceil$, and
\[
 B_j=\frac{4000N/\ln(j-1)-1}{N-1}\,F(j)\quad(j=m-1,m).
\]
Then $K'=\exp(\max(B_{m-1},B_m))$ is a valid conditional multiplier. Its logarithm is the least upper bound obtainable by allowing *arbitrary real* $H>0$, $0<\beta\le1$ subject only to the exclusion $H<F(s_\beta)$. No Diophantine density assertion is involved.

For fixed $j=s_\beta$, the height supremum is $F(j)$ and the positive coefficient of $H$ increases with $\beta$. For the last two bins the upper endpoint is $4000/\ln(j-1)$ approached from below, including when $E_*$ is integral. Both have positive width above $1/N$. Bins $j\le m-2$ contribute at most $F(m-2)$. Since $m-2\le E_*-1$, the coefficient at the upper end of bin $m-1$ is at least $1/((N-1)E_*\ln E_*)$, by $\ln(E_*/(m-2))\ge1/E_*$. Meanwhile $k(m-1)\ge2 k(m-2)$ and $k(m-2)>m-1$. Thus
\[
 \ln(F(m-1)/F(m-2))>1000(m-1)>
 \ln((N-1)E_*\ln E_*).
\]
So all earlier bins are dominated by bin $m-1$. Keeping both last bins avoids any unproved lower bound for the distance from $e^{4000N}$ to the previous integer.

A convenient integer upper bound for this multiplier is $T_4(1800009N)$. Indeed $K'\le\exp F(m)$, $m\le 2^{6000N}$ by $\ln2>2/3$, $\log_2 k(m)\le2m^{300}$, and
$\log_2(1000 k(m)^{10000})<10+20000\cdot 2^{1800000N}<2^{1800009N}-1$ for $N\ge2$. This leaves ample slack for the two natural exponentials. This reduces the last linear coefficient in a four-tier estimate. It does not reach the archive.

[counterexample | refuted | class] **A scalar obstruction even after removing two growth bounds.** Take
\[
 H=3(n+1)\ln K_{\rm SI},\qquad
 \beta=3/(2N),\qquad R=(1-\beta)H .
\]
Then $R\ge H/4$ and the log excess is exactly $\tfrac32\ln K_{\rm SI}$. Yet $\ln H<2^{x+1}$ since $\ln(3(n+1))<2^x$ and $\ln\ln K_{\rm SI}<2^x$. Every eligible $s$ would obey $s\ge\exp(8000N/3)$, already excluding the height floor above.

Now **delete both** `k_lo` and `X_lo` in the scalar requirements, retaining $X>0$, $k\ge1$, $H=X^{1000}$, a positive probe degree and at least one cheap label. Keep just the printed height-gap test of `Effective/Price/Budget.lean` 20–26. From `Scale.lean` 42–51 and `Effective/Params.lean` 61–65, 92–95, the number of channels is $k^6$, the mask budget is $s^{200}$, and the two heights are $TX^{995}$ and $TH$. The test forces
\[
 H^{1/200}=X^5\ \ge\ 1+64s\lceil e^{100k^6s^{200}}\rceil,\qquad
 \ln H\ \ge\ 20000 k^6s^{200}.
\]
But $200\cdot8000N/3>x+1$ for every $n\ge0$. This contradicts the upper bound on $\ln H$ even with one channel. At this height the interval $[H^{50},H^{100}]$ contains primes by Bertrand, so the printed cheap-label family is nonempty. This is a countermodel to an inference from the listed inequalities alone. It is **not an integer triple**, a disproof of SI, or an impossibility result for a different recovery or contact argument. The two-bin envelope is thus still strictly too large for every $n$.


### 1.10 Cross-family countermodels and exact AWS replay

[theorem | independent_audit | class] **Two points and bad primes.** For a rank-two integral matrix with nonzero determinant, take distance one and $\lambda=2$. The local rules force $\exp P_\infty=(\sigma_1+\sigma_2)^2=f+2|\det|$ by a unitary singular value decomposition, where $f$ is the sum of squared entries. At a finite prime with Smith valuations $e\le f_p$, $\exp(P_p-H)=(p^{-2e}+p^{-2f_p})/2$ using unimodular maps and their inverses. Indeed $H=\ln 2$ and the direct sum scales are two and one respectively. AM–GM bounds that ratio below by $p^{-e-f_p}$, and the local norm bound above by $p^{-2e}$. Taking products gives the comparison even for non-diagonal input, including at 2. With more columns the product of the singular values is the square root of the sum of squared maximal minors, at least their gcd. This explains why scalar inflation does not refute A.1. An oblique idempotent with first row $(1,t)$ and second row zero has real norm $\sqrt{1+t^2}$ and finite norm $\max(1,|t|_p)$. Idempotence supplies no contractivity.

[theorem | unchecked | class] **All ranks and arbitrary number fields.** In fact for any nonzero matrix $A$ of rank $r$, distance $d>0$ and $\lambda>0$, let $s_{vi}$ be its positive singular values at infinity or the absolute values of its nonzero local Smith elements at a finite place. Put $d_v'=d+\mathbf1_{v\mid\infty}\lambda/2$. On two sites the unique values forced by the rules are
\[
 H(A)=d\ln r,\qquad P_v(A)=d_v'\ln\Big(\sum_{i=1}^r s_{vi}^{\lambda/d_v'}\Big).
\]
Independently of any plane construction these formulas satisfy the raw local upper and global product inequalities, in the stronger form
\[
 \sum_v n_v(P_v(A)-H(A))\ge
 \frac{\lambda}{2}\ln r+\frac{\lambda}{r}h_F(\wedge^r A),\qquad
 \sum_v n_v\,\mathrm{gap}_v(A)\le
 \lambda\big(h_F(A)-\tfrac12\ln r-r^{-1}h_F(\wedge^r A)\big).
\]
Here $h_F$ is the normalized sum of log Euclidean or max norms of the array, including all maximal minors in the exterior array. Unitary and integral unimodular changes and their inverses are contractions. The direct sum of the nonzero scalars gives the formulas. The upper bound uses the maximum at finite places and $\sum s_i^p\le r^{1-p/2}(\sum s_i^2)^{p/2}$ with $p=\lambda/d_v'<2$ at infinity. For the lower bound use AM–GM and $\prod_i s_{vi}=F_v(\wedge^r A)$ by singular decomposition or Smith reduction. A nonzero minor and the product formula give $h_F(\wedge^r A)\ge0$. This proves the assertions and includes nonprincipal determinantal ideals. Under $A\mapsto c A$ the top minors scale by $c^r$, the heights are unchanged, and locally $P_v$ and the norm term both shift by $\lambda\log|c|_v$. Thus even this strengthened comparison cannot read off a scalar image index.

[theorem | independent_audit | class] **Three sites.** In the little Coppersmith–Winograd tensor of Carbon §1.4 with $d\ge2$, the $d$ rows of each flattening have disjoint nonempty supports. Thus all three cut ranks agree with the $d$-diagonal. On the unit triangle the diagonal value is $\frac32\log_2 d$. Decomposing the other tensor as the sum of three wires of dimension $d-1$ times local vectors gives the upper bound $\log_2(d-1)+\frac32\log_2 3$. Strict separation by **this estimate** occurs precisely for $d\ge25$, since $d^3/(d-1)^2$ increases for $d>3$, $27\cdot23^2=14283>13824$ and $27\cdot24^2=15552<15625$. At $d=2,3$ check directly. No conclusion about the true spectral threshold below 25 follows. The geometric mean on two cuts also fails direct-sum additivity, since vectors $(1,2),(2,1)$ give $3>2\sqrt2$.

[theorem | independent_audit | finite_test] The [standalone checker](../checks/astra63_w20_lane4_r9_adelic_a1_and_abc_tower3_check.py) ran on the authorized worker with `--selftest --math-root <public-checkout> --si-root <archive-checkout> --checkpoint <fresh-directory>`. A second call with `--resume` checked and reused the eight source-keyed receipts. The final replay and resume logs were byte-identical. A checkout-free run omits just the two root options and hence the custody tests. No floating-point comparisons of towers, spectra or logarithms are used as evidence. There were **398,616 suite assertions, 71 distinct corruptions rejected, zero survived**, both exits zero. The total excludes custody and resume bookkeeping. Each control accepts its baseline and rejects the changed input under the same predicate. The stable result digest is `87215497859780b986baeab31330a7b3ad5dec7ea8b03fb70c8326d13cad9bd2`. The fresh replay manifest SHA-256 is `c9de27a0dd3805b3dd7e1fb7a7f39a84f45f6acaa504614cd268ebf0bad1d83c`. The cache is for resumption on trusted storage, not authentication of a third-party computation.

|Suite and checker lines|Checks|Rejected / planted|Exact coverage and examples of rejected changes|
|---|---:|---:|---|
|terminals 107–171|28,832|6/6|20 sharp dyadic blocks, 237 cuts, denominator shortened by one, odd high entry, wrong crossover|
|exact_trace 172–247|114|18/18|Unbiased rounding, centered RMS squared 56, CRT with denominator primes, low/high rates 512 and 50176. Killed normalized trace, correlated columns, wrong field order and early projection.|
|energy 248–356|280,452|5/5|117,649 six-point tree assignments, 24,576 slot incidences with role counts 16, 48, 96 and 96 affine cases. Killed undersized motif, false planar saving, coincident roles, width substitution and biased shear.|
|paths 357–443|10,059|10/10|86 segments, 136 forward triples, 8,192 cap checks. Killed reversed divergence, duplicate tags, noncanonical suffix, selector feedback and deduplication.|
|parity 444–542|690|6/6|16 sweeps, RMS squared 39, 16 copying survivors. Killed omitted signs, wrong boundary or singleton count, norm versus square, crossing seeds and one maximizer for all tests.|
|local 543–612|39,568|9/9|6,016 full-rank integral matrices, the actual 66 columns, D1 dimensions 2 through 8 and OA controls. Killed content-only Smith recovery, integral padding, support loss, contractive oblique maps, wrong contact and principal tangent.|
|thresholds 613–687|22,229|10/10|954 transfer settings, 2,003 symbolic height checks, Laurent interpolation and grouped contact errors. Killed omitted place weights, insufficient cover or tail, no truncation, wrong tower height, radical, tolerance and helper count.|
|exterior 688–775|16,672|7/7|24 rectangular matrices of ranks one to six with scrambled Smith bases, 1,001 lift budgets, 4,095 bin estimates and two small rounding models. Killed a missing minor, wrong exterior degree, wrong finite factor, either bin alone in the models, excessive distinguished lifts and the wrong separation exponent.|

**Total verdict.** The stated implication to H A.1(1–3) receives `SURVIVES_DEEP_AUDIT` at the paper scope in §1.1. Neither `MAJOR_GAP_FOUND` nor `FATAL_REFUTATION` is supported by the reconstruction. The alternate reductions in §§1.2–1.4, 1.7–1.9 have their own tags. They do not promote the remainder of any paper.

## 2. CONDITIONAL / PARTIAL / NUMERIC

* **Full public theorem chain.** The input assumptions in §1.1 include the ordinary spectral extension and strict comparison results, and the general network primitives. A full formal audit would have to certify the uniform trivalent RAM simulations with open pins, particularly the free-path count before precision at T4657–4669 and T4988–5020. The checker exercises small instances and budgets. It does not construct the entire asymptotic network. This report makes no positive or negative judgment on downstream Dedekind ERH, unrequested Hodge assertions, or the Lean proof tree.
* **Transfer.** The sharpened implication in §1.8 uses the separate many-site two-error inequality of T. The two-terminal proof does not supply that premise. To apply the relaxation to any proposed new tensor family first verify the polynomial-family bound for its approximants and price the joint denominator and all suppressed conjugates. The H proof uses its own trace and does not incur those assumptions.
* **ABC.** The calculation in §1.9 uses the cited Witt counts and jet construction when discussing the TeX budget. The revised four-tier bound assumes the printed one-target contradiction. Neither supplies a uniform bound on the excess in the excluded scalar region. To promote the SI conclusion one needs an arithmetic estimate there, or a construction meeting a smaller separation and smaller contact cost together. No new integer counterexample is claimed.

## 3. HUNCHES & UNEXPLORED BRIDGES

none

## 4. FAILED / REFUTED / NEGATIVE REGISTER

[counterexample | refuted | class] The following are proposed rows for [ACTIVE_ERRATA](ACTIVE_ERRATA.md). The tracked register is unchanged. Existing *OA cases* *(private archive)* and [D1](../coach_reviews/review_03_gpt_20261212.md#L340-L365) are scope checks, not new claims against the preprints.

|Proposed key|Rejected inference|Witness and exact scope|
|---|---|---|
|L4-R9-RANK|Two-error identity forces full ordinary rank, or rational rank controls congruence|§1.2 gives rank one at $q=B=4$, and $2^q I$ vanishes modulo $2^q$. Use the actual denominator exponent.|
|L4-R9-ORDER|High and low terms can be split in either order and precision can be fixed inside first|For $G=2^{80},L=2^{-25},Z=1-G-L$, $LZ^3$ exceeds $2^{100}$ in magnitude but $L(Z+G)^3$ costs at most $L$. Equal inner and outer exponents can leave zero high bits. This rejects an absolute termwise estimate.|
|L4-R9-TRACE|Normalize the trace by the extension degree or project factors separately|In $\mathbb Q(\sqrt5)$ the integral element $2^h(1+\sqrt5)/2$ has trace $2^h$. Division loses a bit at two. The rational part of $(1+\sqrt2)(2+\sqrt2)$ is four, while multiplying the two rational parts gives two.|
|L4-R9-CERT|KC-OAI-1 as a universal veto on two sites or on omission of an expensive certificate at a suppressed embedding|§§1.2, 1.6 and 1.8 give valid two-site and selected-only arguments. Keep the all-place size, the good-family bounds and the map-height test. The literal hypotheses of T16.4 are unchanged.|
|L4-R9-INDEX|A projective gap recovers an integral image index or makes a padded metric authentic|In the 66-column frame the gcd of entries and minors goes from $(1,10)$ to $(32,10240)$ under scaling. The normalized singular data are unchanged. In D1, adding all $m=2^{d-1}$ sign columns beginning with one to $I_d$ gives Gram $(m+1)I_d$. The real cost $1/(m+1)$ coexists with integral minimum one. The first coordinate forces support times sup norm at least one on every tensor power. No named arithmetic labels are produced.|
|L4-R9-FINITE|Asymptotic contact control gives an all-input unit constant, or valuation-by-valuation extension gives a fixed-base section|OA-05 has $v_{463297}(67121^{16}+16)=2$ and $463297^{128}>(67121^{16}+16)^9$. For OA-09 the ideal $(u-2,v-2)$ at the generic center of the blowup has cotangent dimension two, hence is not invertible there. Every valuation extension compares the two generators. H uses scalar CRT over a number field, without such a higher-codimension gluing step.|
|L4-R9-TOWER|A cosmetic threshold replacement, deleting only the two largest lower bounds, or improving prime supply alone gives the SI multiplier|§1.9 gives a scalar countermodel at every $n$, even allowing one channel. The obstruction concerns the stated choices of test count, cheap-label height and initial contact, with no claim about untested arithmetic deductions.|

## 5. DO-NOT-REDO & KILL CRITERIA

* If a proof uses only the rational plane, stop the flat induction at $k=1\to2$. If a proposed terminal estimate beats §1.2 on the divisible-block examples, reject it.
* If a construction chooses precision before counting paths and charged exponents, require a structural bound independent of that precision. If seeds cross without coarsening, reject the bounded-block composition. If a purported simultaneous selection maximizes each tensor separately, require the mixed-product separation test.
* If a trace proof discards an embedding without paying its size, reject it. If it only discards the *certificate* at a suppressed embedding, check §1.8's weighted radius budget before rejecting. If it controls the polynomial at the original specialization alone, the Laurent interpolation argument stops.
* If a proposed SI proof with the same cheap and target heights requires $\ln(\mathrm{separation})>(\ln H)/200$ at the §1.9 scalar test, retire that parameter choice. Testing more integer triples or shaving a fixed factor from the final prime interval will not correct it.
* **Next attack.** Re-derive the activation count for a single target with identical auxiliary transport types, retaining only the number of distinguishable tests on that target. At $H=3(n+1)\ln K_{\rm SI}$ the first required inequality is $\ln(1+64s\,m_*)\le(\ln H)/200$ with $s\ge\exp(8000N/3)$. Prove a bound meeting it or exhibit a family of distinct compulsory tests exceeding it. Passing this test would still leave the digit and contact scales to rebuild.

The report and inbox use the same record. For each Markdown digest zero the 64 hex digits in **both** the report and inbox fields, leaving the verifier digest literal, then hash the complete UTF-8 bytes with final LF.

```yaml
completion_record:
  proved: "[implication | independent_audit | class] Adelic A.1(1–3) survives the targeted paper audit with the stated inputs. [theorem | unchecked | class] For r=2^E and q>=4E the rank floor is ceil(qr/(q+B)). The six-point CAT(0) constant is (4+sqrt(13))/4. The external abc parameter floor has a two-bin scalar envelope."
  open_assumptions: "Ordinary spectral and network inputs remain imported. Selected-place transfer uses the many-site two-error bound. The four-tier multiplier assumes the external Case contradiction. SI tower three remains open."
  hunches: "none"
  refuted: "Full rank under both errors, a universal all-conjugate certificate veto, projective index recovery and replacing the abc cutoff while keeping the separation schedule fail in the scopes of Section 4."
  do_not_redo: "Fix outer height before inner precision. Retain all-place size. Reject the current cheap-label schedule whenever 200 log(separation) exceeds log H."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — separates the two-site proof from the many-site transfer and excludes a class of numerical repairs to the archive cutoff."
  audit_needed: "Review the tree and parity reductions, selected-place trace, exterior-height formula and the two-bin endpoint argument independently."
  next_attack: "Bound the number of distinguishable activation tests for one target against log(1+64s mstar) <= (log H)/200 at the scalar witness in Section 1.9."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md 33c3733c7e6f323633a2a63eb3102c4469e616b3e8b01a0d68441c7d34d960e4"
    verifier: "attacks/checks/astra63_w20_lane4_r9_adelic_a1_and_abc_tower3_check.py dfe81da009194f9775505d1ef44613351cc90ac0654813bdff34b547e185d102"
    inbox: "wiki/inbox/20261213-025200_astra63-w20_lane4-r9-adelic-a1-abc-tower3_ce93.md 6b4f8cc6842f5ff52970d4e28f0b3ef40e964caf508408538d0dc257a11fcdd1"
```
