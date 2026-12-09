# Wave 4 Lean verification of W4-01 through W4-04

**All three collected blueprints compiled unchanged. All 116 named theorems passed a transitive axiom check.** W4-02 proves an exact integral denominator criterion. W4-03 proves local analytic transfer and exposes which bound would remove a pole. W4-04 proves a fixed-space dimension inequality, while its two Dedekind product-presentation premises are each equivalent to the conclusion they supply. W4-01 has a build receipt and no collected Lean source.

## Build and axiom evidence

The sources and supplied setups matched the tracked bytes at checkout `dd91638bdae5f3707faaae33960ee537fa69dbe3` and their scratch copies. The compiler reported Lean **4.34.1**, release `5045d0056413266e57c625dcd7c365b10e377c52`, on arm64 macOS. Mathlib HEAD was `d13f23b723b8a846827a245b89c10fc7d3f11612`. A fresh Lake project reused the Wave 3 compiler and Mathlib object cache, with its own object directory first in `LEAN_PATH`. [Wave 3 environment](../wave-03/webui_lean_verify_w3_02_04_astra.md#L5-L20)

| Input | SHA-256 of unchanged source | Lean exit | Errors | Warnings | Named theorems checked |
|---|---|---:|---:|---:|---:|
| *W4-02 · BrandtGraphObstruction.lean* *(private archive)* | `b3ff9a4a88218ff1c67f37efa5679809e3efcf932adbefd201b59e23cbf36337` | 0 | 0 | 0 | 33/33 |
| *W4-03 · BeyondTwinNoGo.lean* *(private archive)* | `c7a413aff2ba01abd936efc49c6ddb58c3269ab29523fa7da50220395f58c25b` | 0 | 0 | 2 | 54/54 |
| *W4-04 · ArtinConverseObstruction.lean* *(private archive)* | `c2b1e788651ac69ba970c3b7cebc1d7c945f9efcf2bb9fcb0db42618f5477431` | 0 | 0 | 0 | 29/29 |
| [W4-03 archive dependency · ArtinHolomorphy.lean](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L60) | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` | 0 | 0 | 1 | Positive control |

Both supplied setups select `isModule: true` with the matching module name and empty import overrides, dynamic libraries, plugins and options. Their SHA-256 digests are `b5226d0223af412981c021a25f35b374d3dc8f524625955dd6f35a43945721fe` for W4-02 and `da8e94cf45395430a5c85bdc035da05fe71400d7bbf3e8677798746eac1f81b8` for W4-04. W4-03 uses ordinary imports. Beyond the prelude, `lean --deps` resolved W4-02 and W4-04 to Mathlib alone, and W4-03 to Mathlib and the freshly compiled archive object. *W4-02 setup* *(private archive)* · *W4-04 setup* *(private archive)* · *W4-03 imports* *(private archive)*

```sh
lean -j2 -o .lake/build/lib/lean/statements_only/ArtinHolomorphy.olean statements_only/ArtinHolomorphy.lean
lean -j2 --setup=BrandtGraphObstruction.setup.json -o .lake/build/lib/lean/BrandtGraphObstruction.olean BrandtGraphObstruction.lean
lean -j2 -o .lake/build/lib/lean/BeyondTwinNoGo.olean BeyondTwinNoGo.lean
lean -j2 --setup=ArtinConverseObstruction.setup.json -o .lake/build/lib/lean/ArtinConverseObstruction.olean ArtinConverseObstruction.lean
```

The unchanged builds emitted the following diagnostics. W4-03 also printed 19 built-in axiom results and W4-04 printed six. W4-02 emitted no compiler output.

```text
BeyondTwinNoGo.lean:174:2: warning: Try `simp at hm` instead of `simpa using hm`

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
BeyondTwinNoGo.lean:651:0: warning: automatically included section variable(s) unused in theorem `BeyondTwinNoGo.one_bad_prime_excludes_archive_system`:
  [NumberField K]
  [NumberField L]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [NumberField K] [NumberField L] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`

statements_only/ArtinHolomorphy.lean:60:8: warning: declaration uses `sorry`
```

Three independent drivers imported one fresh blueprint object apiece and issued `#print axioms` for every named theorem or lemma in source order. All three exited 0. Separate imports preserve the distinction between W4-03’s real archive module and W4-04’s locally defined propositions with the same names. Each printed name matched the source inventory and occurred in the corresponding compiled module.

| Exact transitive axiom set | W4-02 | W4-03 | W4-04 | Total |
|---|---:|---:|---:|---:|
| `propext` | 1 | 1 | 2 | 4 |
| `propext`, `Quot.sound` | 4 | 8 | 9 | 21 |
| `propext`, `Classical.choice`, `Quot.sound` | 28 | 45 | 18 | 91 |
| **All named theorems** | **33** | **54** | **29** | **116** |
| Theorems depending on `sorryAx` or any other axiom outside the three above | 0 | 0 | 0 | 0 |

A second pass inspected **every theorem constant** in each compiled module, including generated equation lemmas, structure projections of proof fields and tactic helpers. Lean’s `collectAxioms` found only the same allowed standard axioms across 73, 91 and 64 constants respectively. All three modules had zero axiom declarations of their own. W4-02 also contains one anonymous numerical `example`. The unchanged build checked it. A scratch driver gave its exact proposition and proof a name and `#print axioms` returned all three standard axioms. The example is recorded separately from the 33 source theorems. *Anonymous example* *(private archive)*

The positive control `#print axioms ArtinHolomorphy.statement` returned `[propext, sorryAx, Classical.choice, Quot.sound]`. The proposition `ArtinHolomorphy.Statement` and `ArtinHolomorphy.ArtinLSeries.IsEulerFactor` each returned only the three standard axioms. Thus the archived admitted theorem contributes to **zero** blueprint proofs. The scratch transcript `logs/all-axioms.log` contains all 116 named results and the labeled anonymous-example replay. Its SHA-256 is `25436d4fd57913747c41a329ca6d033a5761f0f0f71650963120f010c58c944d`. The control has its own `logs/archive-control.log`. [Archived proposition and admitted proof](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L60) · *Use of the definition in W4-03* *(private archive)*

## W4-01 custody

**Locally unverified pending retrieval of `ToricSpreadBound.lean`.** The collected return contains three Markdown files. The build note’s two fenced blocks contain a SHA-256 and a shell command. The full report’s two fenced blocks run Python and Lean. Its 3,201 lines describe the results and quote the first import. The saved response links the Lean source as a separate attachment and contains one shell block. Its two collected copies are byte-identical. Inspection found no embedded Lean program, source attachment, setup JSON or compiler log in this return. *Build note* *(private archive)* · *Full report* *(private archive)* · *Attachment listing* *(private archive)*

The receipt attributes 30 theorems, exit 0, zero errors and zero warnings in 331.114 seconds to the source with SHA-256 `1041b1e30e4f04c26d2cedd528f44c3366dddaa9f86dc4921c4a004d4a48c253`. Those are the originating run’s claims. The local compile status, theorem inventory and axiom dependencies are unknown. The 116 total above includes only the other three blueprints. *Receipt* *(private archive)*

## W4-02 Brandt graph denominators

**The substantive denominator result is an equivalence for every integer multiplier.** Bézout certificates for the primitive vector and the pairing content, together with u = gd and u,g ≠ 0, make integral entrywise clearing equivalent to divisibility by d. For d > 0 this identifies the least positive clearing multiple. A scratch specialization to v = a = (1,−1), u = 2, g = 1 gives exactly the even multipliers. The separately checked zero multiplier clears every matrix. Thus the declaration named `algebra_denominator_multiple` accepts r = 0. To interpret r as a positive order denominator one must supply order membership, positivity and minimality. The discriminant-ratio lemma likewise takes the lattice index identity as a premise. *Clearing criterion* *(private archive)* · *Discriminant reduction* *(private archive)* · *Least positive multiple* *(private archive)*

**The path vector and the finite matrix pair have real computational content.** For k > 0 the 4k−1 coordinates have degree zero, a primitive coordinate, a weighted difference 1 and squared norm 4ᵏ−1. The two explicit matrices have the same factored characteristic polynomial and eigenvalue-7 vectors with norms squared 2 and 14, both with a unit difference. The identification of the monogenic order denominator 14 in both examples is in the report. For the infinite Fowler family the Lean existential quantifies only over m in a scalar growth formula. In particular, the last two scalar lemmas contain neither a graph nor a Rayleigh vector. *Path data* *(private archive)* · *Matrix data and determinants* *(private archive)* · *Scalar Fowler estimates* *(private archive)* · *Integral order calculation* *(private archive)*

The report constructs the spectral path and growing-degree regular Ramanujan family, supplies the delayed-separating all-prime family, and treats the fixed-degree obstructions, two finite cubic benchmarks, discriminant/index identification and toric level checks. Its sharp degree-zero gcd bounds and abc/Szpiro constant conversions also lie outside the blueprint. The full simultaneous small-prime question with a numerical Sturm generation bound remains open even in the report. *Constructions and outstanding condition* *(private archive)* · *Sparse regularization and cubic examples* *(private archive)* · *Lattice specialization* *(private archive)* · *Toric and archive comparisons* *(private archive)* · *Formal scope* *(private archive)*

### Integral projectors

| Declaration | Checked scope | Source |
|---|---|---:|
| `def Primitive` | Primitive means there is an integral coordinate combination of v equal to 1. This excludes a zero vector. | *L28* *(private archive)* |
| `def PairingContent` | PairingContent supplies both divisibility of every coefficient by g and a Bézout combination attaining g. The predicate permits either sign of g. | *L32* *(private archive)* |
| `fraction_integral_iff` | For integers n,d with d ≠ 0, the rational n/d is an integer exactly when d divides n. | *L36* *(private archive)* |
| `rank_one_divisibility_iff` | A primitivity certificate and a content certificate give an equivalence between u dividing every k vᵢ aⱼ and u dividing kg. The reverse and forward implications both hold for arbitrary integer u. | *L50* *(private archive)* |
| `def IntegralMultiple` | IntegralMultiple means every entry k vᵢ aⱼ/u is an integer. The row and column types can differ. The definition by itself imposes neither normalization nor an order action. | *L88* *(private archive)* |
| `integral_multiple_iff` | With both certificates, u,g ≠ 0 and u = gd, the clearing multipliers are exactly the integer multiples of d. The theorem identifies the whole set. | *L93* *(private archive)* |
| `spread_eq_denominator_div_content` | Substitution of u = gd gives u/g² = d/g for g ≠ 0 over the rationals. | *L112* *(private archive)* |
| `algebra_denominator_multiple` | An integer r already known to clear the entries is divisible by d. There is no positivity premise on r, and the theorem takes no algebra or order as an argument. | *L119* *(private archive)* |
| `spread_le_algebra_denominator` | For rationals, g ≥ 1, d ≥ 0, u = gd and the supplied comparison d ≤ r imply u/g² ≤ r. An application must establish d ≤ r. | *L128* *(private archive)* |
| `spread_bound_iff_gluing_bound` | For positive g and u = gd, the proposed spread estimate u/g² ≤ T is equivalent to d ≤ gT. This moves the same bound to the gluing index. | *L138* *(private archive)* |
| `def rankOneProjection` | The rational coordinate map sends x to (∑ aⱼxⱼ/u)v. | *L145* *(private archive)* |
| `rank_one_projection_idempotent` | Under ∑ aᵢvᵢ = u ≠ 0, composing this map with itself gives the same map at every x. | *L150* *(private archive)* |
| `weighted_projector_selfadjoint` | The two weighted matrix entries agree by commutativity. The formula holds even at u = 0 under totalized division. It supplies entry symmetry without any positivity or nondegeneracy hypothesis. | *L168* *(private archive)* |
| `line_plus_kernel_iff` | For an additive map b into ℤ with b(v) = d, one can subtract an integer multiple of v from x into ker b exactly when d divides b(x). A quotient cardinality would also need information on im b. | *L174* *(private archive)* |
| `spread_eq_discriminant_ratio` | For rational scalars, substitute u = gd and the assumed Gram identity u discY = d² discX to obtain u/g² = discY/discX, with the stated nonzero denominators. The identity about actual lattice determinants is an input. | *L191* *(private archive)* |
| `positive_denominator_le_multiple` | A divisor d of a positive integer r satisfies d ≤ r. The supplied positivity of d is unused. | *L203* *(private archive)* |

### Path norm and degree-zero pairing

| Declaration | Checked scope | Source |
|---|---|---:|
| `def pathNorm` | Defines the natural geometric sum ∑_{j<k} 3·4ʲ. | *L209* *(private archive)* |
| `pathNorm_add_one` | Induction gives pathNorm(k) + 1 = 4ᵏ, including k = 0. | *L212* *(private archive)* |
| `pathNorm_exact` | Subtraction yields pathNorm(k) = 4ᵏ − 1 in ℕ. | *L221* *(private archive)* |
| `pathNorm_exponential_lower` | For k > 0, 4ᵏ ≤ 2 pathNorm(k). | *L226* *(private archive)* |
| `path_norm_superpolynomial` | For every real C and natural d there exists k > 0 with C(4k)ᵈ < 4ᵏ − 1. The proof uses exponential domination. The quantified objects are numbers. | *L234* *(private archive)* |
| `least_positive_projector_denominator` | Under the exact clearing hypotheses and d > 0, d clears the entries and d ≤ every positive clearing multiplier. Positivity singles out the reported least positive denominator. | *L261* *(private archive)* |
| `pairing_on_degree_zero` | For ∑ xᵢ = 0, subtracting a common constant from every coefficient leaves the pairing unchanged. | *L275* *(private archive)* |
| `pairing_difference` | Computes two scalar terms, aᵢ·1 + aⱼ·(−1) = aᵢ − aⱼ. A basis and an equality of image ideals require a further argument. | *L282* *(private archive)* |
| `example` | The anonymous example computes 105/21² = 5/21, 105/21 = 5 and the strict inequality 5/21 < 5. Its expression contains only rational numbers. | *L285* *(private archive)* |
| `abbrev PathVertex` | Groups the path coordinates as two copies of Fin k and one of Fin (2k − 1). | *L290* *(private archive)* |
| `def pathVector` | Assigns the coordinates +2ʲ, −2ʲ and 0 on those three pieces. | *L293* *(private archive)* |
| `def pathWeight` | Assigns weights 1, 2 and alternating 2/1 respectively. | *L298* *(private archive)* |
| `pathVector_degree_zero` | The signed coordinate pairs cancel, so their ordinary sum is zero for every k. | *L303* *(private archive)* |
| `pathVector_primitive` | For k > 0, the first positive coordinate is 1 and furnishes an explicit primitivity certificate. | *L307* *(private archive)* |
| `pathVector_content_one_witness` | For k > 0, two weighted coordinates differ by 1. This gives a generator of the difference ideal. The theorem returns the two indices. | *L313* *(private archive)* |
| `pathVertex_card` | For k > 0 the regrouped vector has exactly 4k − 1 entries. | *L320* *(private archive)* |
| `pathVector_weighted_norm` | The weighted norm of the actual integer vector is 4ᵏ − 1 for every k. Together with the unit difference this supplies the stated numerical spread for these vector data. | *L327* *(private archive)* |

### Finite spectra and scalar graph estimates

| Declaration | Checked scope | Source |
|---|---|---:|
| `def isoA` | Defines the first explicit 3 × 3 integer matrix, with first row (9,2,9). | *L352* *(private archive)* |
| `def isoB` | Defines the second explicit 3 × 3 integer matrix, with first row (3,11,6). | *L353* *(private archive)* |
| `def isoVA` | Defines the vector (1,−1,0). | *L354* *(private archive)* |
| `def isoVB` | Defines the vector (1,2,−3). | *L355* *(private archive)* |
| `isospectral_finite_checks` | Both matrices are symmetric with row sums 20. The specified vectors have eigenvalue 7, degree zero, squared norms 2 and 14, and an explicit coordinate difference 1 in each case. | *L358* *(private archive)* |
| `isoA_characteristic` | For every integer x the first determinant det(xI − A) equals (x − 20)(x − 7)(x + 7). | *L368* *(private archive)* |
| `isoB_characteristic` | The second determinant has the same factorization for every integer x. | *L375* *(private archive)* |
| `isospectral_ramanujan_square_check` | Checks the numerical Ramanujan inequality 7² ≤ 4·19 for the two matrices. | *L382* *(private archive)* |
| `path_kernel_recurrences` | Verifies the two scalar local kernel recurrences for the signed powers of 2. | *L386* *(private archive)* |
| `def pathContinuant` | Defines the integer sequence with initial values 1,3 and recurrence Dₙ₊₂ = 3Dₙ₊₁ − 2Dₙ. | *L394* *(private archive)* |
| `pathContinuant_exact` | Proves Dₙ = 2ⁿ⁺¹ − 1 for that recurrence. Connecting it to a path determinant requires the tridiagonal model. | *L400* *(private archive)* |
| `fowler_complement_spread_superpolynomial` | For every C ≥ 0 and natural d, some m > 0 has C(12 + 6m)ᵈ < (22 + 2·4ᵐ + 6m)/9. The quantified witness is a natural number. | *L411* *(private archive)* |
| `cubic_complement_ramanujan_square` | From \|a\| ≤ 3 and ℓ ≥ 4 the scalar bound (−1 − a)² ≤ 4ℓ follows. The interpretation of −1 − a as a graph eigenvalue is external. | *L433* *(private archive)* |
| `cubic_fowler_rayleigh_obstruction` | Checks 534² − 8·187² = 5404 and (534/187)² > 8. The induced graph, its test vector and the Rayleigh comparison occur in the report. | *L446* *(private archive)* |

## W4-03 Finite twins and local analytic transfer

**Equal prefixes force equality of every finite statistic displayed.** This includes arbitrary multipliers, the complete divisor Gram matrix and every deterministic function of the Procrustes input. The finite cancellation predicate can still succeed for every Euler system. For any cutoff B and multiplier η, take w(0) = 1 and w(n) = 0 at positive n. This weight is active, yet `eulerCoefficient u 0 = 0`, so the finite bound holds even at ε = 0. A scratch proof checked these quantifiers directly. *Prefix and finite target* *(private archive)* · *Matrix statistics* *(private archive)*

**The local results use genuine meromorphic orders.** A finite ratio of the displayed unitary Euler factors is analytic and nonzero on Re(s) > 0 and preserves the order of every meromorphic germ there. Under punctured equality with a unit times the genuine twist, absolute analyticity of the deformed twist provides an analytic extension across the point. The result is conditional for each nontrivial index and point in a chosen set. A singleton twist type or an empty set makes that family conclusion vacuous. On a genuine family the analytic-unit and absolute-holomorphy premises both require proofs. *Euler corrections* *(private archive)* · *Local extension and twist hypotheses* *(private archive)*

**Removability requires a bound on the quotient itself.** The finite moment must include a distinguished term identified with J/R throughout a punctured neighborhood. A singleton family reduces the premise to a pointwise uniform bound on that quotient. The lemma also admits R identically zero because Lean’s totalized complex division gives J/0 = 0, which a scratch check confirmed. The stronger order-comparison lemmas explicitly require finite orders for J and R and thereby exclude that denominator. The analytic cancellation predicate excludes the zero weight, but for the zero coefficient sequence the predicate is exactly weight admissibility. The separately defined Mellin map can be any function. Scratch proofs show that a constantly zero map has no detectors, and a constantly one map makes every admissible weight a detector. An arithmetic application needs the actual coefficients, an actual transform and nonzero Mellin value at the pole. *Quotient hypotheses* *(private archive)* · *Cancellation and detection* *(private archive)*

The sharp M ≥ 4k obstruction has explicit integer witnesses. The report identifies M with a splitting-field zeta order, supplies the character theory, class-field reciprocity, Chebotarev limit, analytic estimates and restricted GL₃ converse argument. The finite arithmetic experiments, conductor range, functional-equation and Mellin/L² asymptotics are outside the Lean file. Neither finite-prefix repair nor the local-unit theorem constructs the historical twin or supplies its absolute holomorphy. The report explicitly conditions its global conclusion on the genuine twist data. *Report scope* *(private archive)* · *Converse and unit premise* *(private archive)* · *Moment and multiplicity* *(private archive)* · *Formal boundary* *(private archive)*

### Finite coefficients, twists and matrices

| Declaration | Checked scope | Source |
|---|---|---:|
| `def PrefixAgree` | Equality at every natural index n ≤ B, including 0. | *L33* *(private archive)* |
| `def eulerCoefficient` | Builds a coefficient by multiplying the supplied prime-power data over the prime divisors of n. It sets a(0) = 0 and the empty product at 1 is 1. | *L37* *(private archive)* |
| `def repairLocalPrefix` | At each p ≤ B takes the first local table for every exponent. At larger p it takes the second table. | *L40* *(private archive)* |
| `eulerCoefficient_prefix_of_local_prefix` | Agreement of the local tables through B at every exponent gives equality of the constructed global coefficients through B. Every prime divisor of a positive n ≤ B is ≤ B. | *L43* *(private archive)* |
| `repaired_euler_prefix_agrees` | Splicing the tables gives exactly the genuine prefix for every input pair. The tables are arbitrary functions. | *L54* *(private archive)* |
| `repaired_local_tail_unchanged` | At p > B the splice equals the twin table by definition. | *L61* *(private archive)* |
| `def weightedTwist` | Sums w(n)η(n)a(n) from n = 0 through B. The multiplier η need not be a character. | *L66* *(private archive)* |
| `weightedTwist_eq_of_prefix` | Equal prefixes give equal single weighted sums by pointwise substitution. | *L69* *(private archive)* |
| `every_twisted_prefix_eq` | The same equality holds as a function of an arbitrary index of multipliers. There is no bound on the family size and each sum still reads only the prefix. | *L79* *(private archive)* |
| `def ActiveWeight` | Requires a nonzero w(n) somewhere in 0,…,B. The index 0 is eligible. | *L86* *(private archive)* |
| `def FiniteCancellationTarget` | Requires an active weight and a single bound on the finite sum by ε√B. There is no normalization of w or η, or requirement that w sees a nonzero coefficient. | *L90* *(private archive)* |
| `zero_weight_excluded` | The identically zero weight violates the activity conjunct for every a,η,ε. | *L93* *(private archive)* |
| `finite_target_iff_of_prefix` | The finite target has the same truth value on equal prefixes because its sum is equal. Its satisfaction for either sequence is a separate question. | *L98* *(private archive)* |
| `def divisorMatrix` | Constructs the B × B divisor matrix indexed by 1,…,B. Its entries are zero or a((i+1)/(j+1)). | *L106* *(private archive)* |
| `divisorMatrix_eq_of_prefix` | Equal prefixes give the very same divisor matrix. | *L109* *(private archive)* |
| `def weightedDivisorGram` | Defines D* Ω D from that matrix. Ω can be any complex matrix of the required size. | *L118* *(private archive)* |
| `entire_Gram_eq_of_prefix` | The complete weighted Gram matrices agree for equal prefixes and fixed Ω. | *L122* *(private archive)* |
| `off_diagonal_eq_of_prefix` | Evaluation at i,j preserves Gram equality. The i ≠ j hypothesis is unused because every entry agrees. | *L129* *(private archive)* |
| `def procrustesInput` | Defines the two-sequence matrix D₂ D₁*, the input to the Procrustes statistic. | *L135* *(private archive)* |
| `procrustesInput_eq_of_prefix` | Equality of both prefixes implies equality of those matrices. | *L138* *(private archive)* |
| `every_procrustes_statistic_eq` | Applying any function T to equal input matrices gives equal outputs. This is congruence. It computes no singular values or optimized extremum. | *L146* *(private archive)* |

### Euler factors, units and twisted holomorphy

| Declaration | Checked scope | Source |
|---|---|---:|
| `def primePowerTerm` | Defines the exponential exp(−s log p) for a real base p. | *L155* *(private archive)* |
| `primePowerTerm_norm_lt_one` | For p > 1 and Re(s) > 0 this exponential has norm < 1. | *L158* *(private archive)* |
| `unitary_linear_factor_nonzero` | For ‖α‖ ≤ 1 and ‖z‖ < 1, the factor 1 − αz is nonzero. | *L167* *(private archive)* |
| `def finiteEulerCorrection` | Forms a finite product of ratios of linear Euler factors. The input bases are real numbers and the coefficients are freely supplied. | *L178* *(private archive)* |
| `finiteEulerCorrection_nonzero` | For bases > 1, both reciprocal-root families bounded in norm by 1, and Re(s) > 0, the product is nonzero. | *L183* *(private archive)* |
| `finiteEulerCorrection_differentiableAt` | Pointwise complex differentiability follows from the exponential and the bounded denominator roots. The numerator roots can be arbitrary. | *L194* *(private archive)* |
| `finiteEulerCorrection_analyticAt` | Differentiability across the open half-plane gives analyticity at each point there, with the same denominator assumptions. | *L213* *(private archive)* |
| `finiteEulerCorrection_order_zero` | Including unit bounds on the numerator roots gives actual Mathlib meromorphic order zero. | *L223* *(private archive)* |
| `finite_unitary_repair_preserves_order` | Multiplying any meromorphic germ by the specified finite correction preserves its order on Re(s) > 0. To apply this to two systems one must identify their ratio with the correction. | *L234* *(private archive)* |
| `analytic_unit_order_zero` | Every analytic germ nonzero at the point has meromorphic order zero. | *L253* *(private archive)* |
| `analytic_unit_mul_preserves_order` | Multiplying a meromorphic germ by such a unit preserves its order. | *L259* *(private archive)* |
| `analytic_unit_mul_analytic_iff` | For pointwise multiplication of actual functions, analyticity of U·F at the point is equivalent to analyticity of F there when U is an analytic unit. | *L268* *(private archive)* |
| `punctured_unit_relation_preserves_order` | If flat and U·F agree on a punctured neighborhood, their germ relation yields equal orders for flat and F. Their assigned values at the point may differ. | *L279* *(private archive)* |
| `absolute_holomorphy_transfers_through_unit` | Analyticity of flat, meromorphy of F and the punctured unit relation supply an analytic extension agreeing with F off the point. | *L285* *(private archive)* |
| `nontrivial_twist_holomorphy_transfer` | Applies the preceding extension for each nontrivial index and point in a supplied set. Meromorphy, a nonvanishing analytic unit, agreement of germs and absolute analyticity of flat are hypotheses for every such pair. | *L297* *(private archive)* |

### Finite class data and integral order constraints

| Declaration | Checked scope | Source |
|---|---|---:|
| `def classEnergy` | Defines the finite weighted sum ∑ μ(c)‖a(c)−b(c)‖². There is no group or probability normalization in its type. | *L314* *(private archive)* |
| `classEnergy_nonneg` | Nonnegative weights give nonnegative class energy. | *L318* *(private archive)* |
| `classEnergy_eq_zero_iff` | Strictly positive weights on every class make energy zero equivalent to equality of the two functions. | *L325* *(private archive)* |
| `def empiricalEnergy` | Averages the squared difference over the first N values of an arbitrary sequence of class labels. | *L340* *(private archive)* |
| `finite_quotient_rigidity` | Full-support weights and two limits of that same empirical energy, one to class energy and one to zero, force equality by uniqueness of limits. Application to primes needs both limit proofs. | *L347* *(private archive)* |
| `structure PacketOrders` | Eight integer fields carry six nonnegativity hypotheses and four linear identities. The structure has no meromorphic functions. | *L359* *(private archive)* |
| `PacketOrders.no_pole_iff` | From j = r + a one gets r ≤ j exactly when a ≥ 0. | *L379* *(private archive)* |
| `PacketOrders.simple_denominator_covered` | For integral orders with the stated packet constraints, r ≤ 1 implies r ≤ j. The parity information in 2j = p + q + r matters. | *L384* *(private archive)* |
| `PacketOrders.pole_requires_double_denominator` | A negative a forces r ≥ 2 by the previous conclusions. | *L392* *(private archive)* |
| `def obstructionOrders` | Constructs a ledger (p,q,r,j,z,t,a,b) = (0,0,2k,k,0,k,−k,k) for each natural k. All constraints are discharged. | *L399* *(private archive)* |
| `obstructionOrders_negative` | That explicit ledger has a < 0 for k > 0. | *L419* *(private archive)* |
| `unbounded_formal_pole_depth` | Its gap r − j equals k for every natural k, giving arbitrarily large formal pole depths. | *L424* *(private archive)* |
| `rational_test_blindness` | Assuming m₃ = m₃′ cancels the terms −km₃ and +km₃′ in an integer linear expression. The representation-theoretic equality is an input. | *L432* *(private archive)* |
| `all_rational_tests_blind` | The cancellation holds simultaneously for any indexed family satisfying that same equality at every index. | *L440* *(private archive)* |
| `def regularCharacter` | The vector (1,3,3,4,5) in ℤ⁵. | *L456* *(private archive)* |
| `def trivialCharacter` | The vector (1,0,0,0,0) in ℤ⁵. | *L457* *(private archive)* |
| `def chi3Character` | The vector (0,1,0,0,0) in ℤ⁵. | *L458* *(private archive)* |
| `def chi5Character` | The vector (0,0,0,0,1) in ℤ⁵. | *L459* *(private archive)* |
| `def packetPCharacter` | The vector (0,1,1,0,0) in ℤ⁵. | *L460* *(private archive)* |
| `def packetQCharacter` | The vector (0,1,0,1,1) in ℤ⁵. | *L461* *(private archive)* |
| `regular_character_certificate` | Checks the regular-character identity coordinatewise on these six supplied vectors. Identifying them with actual A₅ characters needs the character-theoretic calculation. | *L463* *(private archive)* |
| `def regularOrder` | Defines M = z + 3a + 3b + 4c + 5d for arbitrary integers. | *L472* *(private archive)* |
| `regular_order_certificate` | The polynomial identity M + 4a = z + 3(a+b) + 4(a+c+d) + d holds identically. | *L475* *(private archive)* |
| `regular_order_ge_four_pole_order` | If a = −k and z, a+b, a+c+d, d are nonnegative, then M ≥ 4k. The identification with splitting-field zeta multiplicity is external. | *L484* *(private archive)* |
| `regular_order_lt_four_forces_no_pole` | With those four nonnegativity assumptions, M < 4 implies a ≥ 0. | *L493* *(private archive)* |
| `theta_attains_four` | Checks M = 4 and the vanishing of the two displayed packet sums at (0,−1,1,1,0). | *L500* *(private archive)* |
| `theta_scaled_attains_four` | The scaled integer vector (0,−k,k,k,0) attains M = 4k. This supplies sharpness in the integer model. | *L505* *(private archive)* |
| `xi_has_regular_order_five` | Evaluates M = 5 at the Xi vector (0,−1,1,0,1). | *L510* *(private archive)* |

### Local estimates, weights and the archive interface

| Declaration | Checked scope | Source |
|---|---|---:|
| `finite_moment_controls_one` | If the sum of squared norms is ≤ B², B ≥ 0 and the chosen index belongs to the finite set, its norm is ≤ B. | *L515* *(private archive)* |
| `quotient_removable_of_uniform_moment` | Assumes a neighborhood, punctured differentiability of J/R, an included term equal to J/R and a uniform bound on the whole sum of squares there. Resetting J/R at the center to its punctured limit yields differentiability on the neighborhood. | *L526* *(private archive)* |
| `quotient_limit_iff_order_comparison` | For actual meromorphic germs of explicitly finite integer orders j,r, a finite punctured limit of J/R exists exactly when r ≤ j. The finiteness hypotheses exclude the identically zero denominator germ. | *L546* *(private archive)* |
| `order_comparison_of_bounded_quotient` | Eventual punctured differentiability and bounded distance from the center value of J/R give r ≤ j under the same finite-order hypotheses. The required quotient bound is an input. | *L560* *(private archive)* |
| `def AdmissibleWeight` | A nonzero smooth real weight whose closed support is contained in [1,2]. | *L573* *(private archive)* |
| `def smoothedSum` | A finite smoothed sum ∑ w(n/X)a(n) with upper cutoff ⌊2 max(X,0)⌋. The coefficient sequence is arbitrary. | *L576* *(private archive)* |
| `def SqrtCancellation` | Admissibility together with the little-o(√X) condition as real X tends to infinity. This declaration defines an estimate. | *L579* *(private archive)* |
| `analytic_target_excludes_zero` | The zero weight contradicts the explicit admissibility conjunct. | *L583* *(private archive)* |
| `abbrev MellinFunctional` | An unrestricted function taking a weight and a complex point to a complex number. | *L591* *(private archive)* |
| `def PoleDetectingWeight` | Requires admissibility and a nonzero value of the supplied functional at the given point. | *L595* *(private archive)* |
| `def PoleDetectingCancellation` | Requires square-root cancellation and a nonzero functional value at the given point. | *L598* *(private archive)* |
| `pole_detecting_weight_is_nonzero` | Extracts w ≠ 0 from the admissibility conjunct of a detecting weight. | *L602* *(private archive)* |
| `mellin_zero_prevents_detection` | A zero functional value contradicts the second conjunct of detection. | *L606* *(private archive)* |
| `detected_residue_coefficient_nonzero` | Two assumed nonzero complex numbers, the supplied residue and the functional value, have nonzero product. | *L611* *(private archive)* |
| `pole_detecting_target_excludes_zero` | The zero weight is excluded because the cancellation predicate already excludes it. | *L616* *(private archive)* |
| `def LocalL2DetectingWeight` | Requires continuity at γ₀ and strict positivity there. This is a local predicate. | *L623* *(private archive)* |
| `localL2_weight_is_nonzero` | Local positivity prevents the entire weight function from being zero. | *L626* *(private archive)* |
| `localL2_weight_eventually_bounded_below` | Continuity and strict positivity give w(t) > w(γ₀)/2 throughout some neighborhood. No integral enters the theorem. | *L632* *(private archive)* |
| `def ArchiveCompatibleEulerSystem` | Requires the archive’s actual inertia/Frobenius determinant predicate for the proposed polynomial at every height-one prime, for the fixed representation. | *L646* *(private archive)* |
| `one_bad_prime_excludes_archive_system` | A witness prime where that predicate fails negates its universal closure. The theorem takes the failed prime as a hypothesis. | *L651* *(private archive)* |

## W4-04 Fixed spaces and Dedekind presentations

**The compositum dimension inequality is proved for actual representations.** The invariants of the subgroup generated by H,K are the intersection of their fixed spaces. The sum of their fixed spaces lies in the invariants of H ∩ K. The dimension formula then gives the nonnegative multiplicity difference. The subsequent trivial-character check is the integer identity 1 + 1 − 1 − 1 = 0. Interpreting those dimensions as induced-character multiplicities and producing the analytic factors are further mathematical steps. *Fixed-space declarations* *(private archive)* · *Report’s Artin-factorization argument* *(private archive)*

**Each product-presentation premise is equivalent to its target clause.** The supplied proofs map a finite presentation to an entire witness by multiplying its factors. Conversely, from any witness g to the quotient or compositum clause, take n = 1 and make g the sole factor. The two reverse implications compiled in a separate scratch driver. Thus `full_dedekind_of_product_presentations` conjoins two premises already equivalent to the two Dedekind clauses. In the equal-field case an empty product can supply 1 when the zeta identity permits it. The global premises still quantify over every allowed field or field pair. No theorem in this file derives these presentations from `ArtinHolomorphy.Statement`. *Product types and proofs* *(private archive)*

All **nine** copied `def` declarations matched their archive counterparts text-for-text from declaration header through body (five Artin, three Dedekind and one ERH). The separate parser utility is optional. The unchanged build ran with its source/output environment variables unset. The supplied report gives the normal-closure, representation decomposition, Frobenius reciprocity and local-to-global Euler-product identifications needed for its mathematical Artin-to-Dedekind implication. Those constructions have no Lean proof here, so this blueprint adds **zero** full-file Artin-to-Dedekind edges. *Copied interfaces* *(private archive)* · [Artin original](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L60) · [Dedekind original](../../statements_only/statements_only/DedekindConjecture.lean#L10-L24) · [ERH original](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L15) · *Report’s full implication* *(private archive)*

The collision ledger is inhabited, with l₃ = −1 and five nonnegative packet orders. Its existence proves feasibility for integer identities. The report constructs an analytic witness to selected functional equations and explains where Dirichlet normalization fails. The multiplicity bounds M ≥ 4k and M ≥ 8 for a negative even order are integer consequences of the stated signs and parity. Prime orthogonality, the identification of the second moment with an integral sum of squares, root-number parity, the 17-packet and subgroup tests, and the global converse theorem belong to the report or verifier. The report obtains no finite conductor cutoff. *Analytic witness* *(private archive)* · *Converse hypotheses* *(private archive)* · *Conductor scope* *(private archive)* · *Multiplicity and subgroup tests* *(private archive)*

### Copied archive definitions

| Declaration | Checked scope | Source |
|---|---|---:|
| `def ArtinHolomorphy.ArtinLSeries.inertiaInvariants` | The invariants submodule for the restriction of ρ to the inertia subgroup of Q. | *L34* *(private archive)* |
| `def ArtinHolomorphy.ArtinLSeries.IsFrobeniusAt` | The Frobenius congruence at a prime, quantified over every integral element of the extension. | *L38* *(private archive)* |
| `def ArtinHolomorphy.ArtinLSeries.IsEulerFactor` | A prime Q above v, a Frobenius element and an induced endomorphism on inertia invariants whose determinant describes the local polynomial. | *L41* *(private archive)* |
| `def ArtinHolomorphy.ArtinLSeries.ArtinConjecture` | Quantifies over the number fields and a nontrivial irreducible action. It asks for local factors and, for any compatible family, an entire function with the required product on Re(s) > 1. | *L49* *(private archive)* |
| `def ArtinHolomorphy.Statement` | Aliases the Artin conjecture proposition. | *L64* *(private archive)* |
| `def DedekindConjecture.Quotient` | For each number-field extension asks for an entire g with gζₖ = ζ_K on Re(s) > 1. | *L75* *(private archive)* |
| `def DedekindConjecture.Compositum` | For each pair of intermediate number fields asks for an entire g with gζ_Kζ_M = ζ_{K⊔M}ζ_{K⊓M} there. | *L80* *(private archive)* |
| `def DedekindConjecture.Statement` | Conjoins the quotient and compositum clauses. | *L87* *(private archive)* |
| `def ExtendedRiemannHypothesis.Statement` | Asks for an entire continuation of (s−1)ζ_F from Re(s) > 1 with every zero in Re(s) > 0 on Re(s) = 1/2. The definition imposes a location condition only. | *L95* *(private archive)* |

### Fixed spaces and the two Dedekind clauses

| Declaration | Checked scope | Source |
|---|---|---:|
| `def fixedSpace` | Defines the fixed submodule via representation invariants of the subgroup restriction. | *L115* *(private archive)* |
| `mem_fixedSpace_iff` | Membership is equivalent to the subgroup lying in the vector stabilizer. | *L118* *(private archive)* |
| `fixedSpace_antitone` | Larger subgroups have smaller fixed spaces. | *L126* *(private archive)* |
| `fixedSpace_sup` | The fixed space of the generated subgroup H ⊔ K is the intersection of the two fixed spaces. | *L132* *(private archive)* |
| `fixedSpace_sum_le_inf` | The sum of the two fixed spaces lies in the fixed space of H ⊓ K. | *L137* *(private archive)* |
| `compositum_multiplicity_nonnegative` | The sum of the dimensions fixed by H ⊓ K and H ⊔ K dominates the sum for H and K. This holds for any finite-dimensional complex representation, without an irreducibility hypothesis. | *L145* *(private archive)* |
| `compositum_trivial_multiplicity` | Proves the integer identity 1 + 1 − 1 − 1 = 0. Its application to the coefficient of the trivial representation needs the fixed-dimension interpretation. | *L156* *(private archive)* |
| `finite_entire_product_witness` | Given entire factors and their half-plane product identity, their finite product is the requested entire witness g. Empty products give g = 1 when the identity permits it. | *L163* *(private archive)* |
| `def QuotientProductPresentations` | For every extension, postulates a finite family of arbitrary entire functions whose product realizes the quotient identity. A single factor is allowed. | *L173* *(private archive)* |
| `def CompositumProductPresentations` | Postulates the analogous finite product for each pair of intermediate fields. Neither presentation requires the factors to arise from a representation. | *L180* *(private archive)* |
| `quotient_of_product_presentations` | Passes the supplied quotient presentation to the finite-product lemma, obtaining the exact copied Quotient clause. | *L189* *(private archive)* |
| `compositum_of_product_presentations` | Passes the supplied compositum presentation to that lemma, obtaining the exact copied Compositum clause. | *L195* *(private archive)* |
| `full_dedekind_of_product_presentations` | Pairs the preceding two conclusions into the copied Dedekind Statement. Its only two premises are the presentations. There is no Artin-holomorphy premise in the signature. | *L201* *(private archive)* |

### Collision ledgers and local denominators

| Declaration | Checked scope | Source |
|---|---|---:|
| `structure OrderLedger` | Seven integers with j = r + l₃, 2j = p + q + r and ζ + q = f₁₀ + l₃. Positivity and any interpretation as function orders must be supplied separately. | *L209* *(private archive)* |
| `collision_forces_simple_pole` | From r = 2, j = 1, the first ledger identity gives l₃ = −1. | *L221* *(private archive)* |
| `collision_forces_pq_sum_zero` | The same collision in the second ledger identity gives p + q = 0. | *L226* *(private archive)* |
| `collision_forces_f10_one` | With ζ = q = 0 as well, the third identity gives f₁₀ = 1. | *L231* *(private archive)* |
| `def minimalCollision` | Instantiates (p,q,r,j,ζ,f₁₀,l₃) = (0,0,2,1,0,1,−1) and proves the three identities. | *L238* *(private archive)* |
| `minimalCollision_packets_nonnegative` | All five displayed packet fields of that concrete ledger are nonnegative. | *L250* *(private archive)* |
| `packet_order_identities_alone_do_not_imply_quotient_nonnegative` | Exhibits the same ledger as a witness to five nonnegative packet orders and a negative l₃. Its objects are integers. | *L257* *(private archive)* |
| `even_central_order_excludes_simple_zero` | An even integer j cannot be 1. No functional equation appears in the theorem. | *L265* *(private archive)* |
| `even_central_orders_exclude_simple_quotient_pole` | If r and j are even, their difference l₃ cannot be −1. The parity of the genuine orders is an input. | *L269* *(private archive)* |
| `unitary_local_factor_ne_zero` | For ‖α‖ ≤ 1 and ‖z‖ < 1, the complex denominator 1 − αz is nonzero. | *L279* *(private archive)* |
| `euler_variable_norm_lt_one` | For a real p > 1 and Re(s) > 0, the complex power p⁻ˢ has norm < 1. | *L291* *(private archive)* |
| `finite_unitary_euler_denominator_ne_zero` | For that fixed p, the finite product of the local linear denominators is nonzero when each root parameter has norm ≤ 1. This is pointwise on Re(s) > 0. | *L298* *(private archive)* |

### Multiplicities and prime orthogonality

| Declaration | Checked scope | Source |
|---|---|---:|
| `a5_regular_order_identity` | Checks the integer identity M + 4a = z + 3(a+b) + 4(a+c+d) + d with M = z + 3a + 3b + 4c + 5d. | *L311* *(private archive)* |
| `a5_zeta_multiplicity_bound` | From a = −k and nonnegativity of z, a+b, a+c+d, d, obtains M ≥ 4k. | *L317* *(private archive)* |
| `a5_symmetric_zeta_multiplicity_bound` | Interchanges the two degree-three coordinates. With b = −k it needs nonnegativity of b+c+d in place of a+c+d to give M ≥ 4k. | *L324* *(private archive)* |
| `a5_small_zeta_order_excludes_pole` | Under the first set of sign assumptions, M < 4 forces a ≥ 0. | *L331* *(private archive)* |
| `a5_even_pole_requires_eightfold_zeta_zero` | If a is both negative and even under those assumptions, then M ≥ 8. Arithmetic identification of M and a and the central parity argument are separate steps. | *L337* *(private archive)* |
| `integer_square_at_least_one` | A nonzero integer has square at least 1. | *L350* *(private archive)* |
| `integral_norm_one_single_constituent` | If a finite integral multiplicity vector has sum of squares 1, exactly one coefficient is ±1 and all others vanish. The hypothesis excludes the zero vector and an empty index type. | *L357* *(private archive)* |
| `positive_degree_selects_positive_constituent` | For one coefficient of sign ±1, a positive degree d and positive total D = md force m = 1. | *L391* *(private archive)* |
| `integral_norm_one_positive_degree` | The square sum 1 and positive total weighted degree with positive constituent degrees force a single +1 coefficient. Identifying the prime second moment with the square sum is the representation-theoretic and analytic input. | *L401* *(private archive)* |

### Parser utility

| Declaration | Checked scope | Source |
|---|---|---:|
| `partial def SourceAudit.syntaxJson` | Serializes Lean syntax trees to JSON. The optional command below it parses three supplied archive texts if the input directory and output file are configured. This is a metaprogram, outside the theorem count. | *L438* *(private archive)* |
