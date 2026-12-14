# Wave 14 dispatch manifest for 5.6 Pro

Sixteen independent pure-mathematics probes are staged at research pin `b10e530b2a3ca5e3eff6e423b527641cc8157d9e`. The design uses 16 of the 23 lanes named in the brief, with seven lanes in reserve. The operator keeps this manifest and the two scoring keys.

## Dispatch

| Probes | What the solver receives | Session |
|---|---|---|
| P01–P06, P09–P12, P14 | The corresponding prompt body and the original `statements_only.tar` | One fresh 5.6 Pro conversation per row of the fingerprint table |
| P13, P15, P16 | The corresponding prompt, the same TAR, and the pinned Lean sources listed below for that lane | One fresh 5.6 Pro conversation per probe |
| P07 and P08 | Only the individual plain-text body, including the lines BEGIN PYTHON and END PYTHON | Two separate fresh 5.6 Pro conversations with empty context |

For each blind lane use a fresh context without shared files, prior answers, project instructions or conversational memory. Paste its body, starting at the mathematical title. Withhold its filename, ID, source citations, keys, sibling probe, TAR and any description of expected targets. Save the first complete answer and its original forecast table before revealing anything. Keep both conversations isolated through scoring. The frozen ring inclusion is part of both visible tests.

The three Lean prompts embed the exact interface they attack. The TAR contains the archive declarations. The following existing repository files supply the complete proof sources that the three probes ask to inspect verbatim. Match their bytes to the pin before dispatch. Include the quadratic-chart support source in P13 so the receiver has every project import for a local replay with Mathlib v4.34.1.

| Lane | Native source at the research pin | Bytes | SHA-256 |
|---|---|---:|---|
| P13 | [Module 84](../lean_direct/DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean) | 52,459 | `ff482a31fe9ac391b9386f4a3b5a589aa78654e6a0511e0cda36ff2ea859bd45` |
| P13 direct import | [Quadratic-chart counting support](../lean_direct/Wave6_R9_AlgebraicCore_And_W5_Hardening.lean) | 42,174 | `4aa466dd80324e1b4ee7c18725b4dabe8b7267cab873dace19a5aa5066c25ffb` |
| P15 | [Module 86](../lean_direct/DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean) | 23,060 | `94075b7f6dc332f009cc62496ba51ae30bf976b182057f8c6daab26b4f74d4e4` |
| P16 | [Module 73](../lean_direct/DirectArrow_W10_SkolemPositivity_SkolemProblem.lean) | 61,011 | `67f341a48121f8362f2953c88c5b1c8cce589e7b3a294efdba167239bfcd0da2` |

## What changes since Waves 12 and 13

The two pinned manifests describe all 32 earlier assignments. The degree-seven task in W12-P12 has a historical degree-six filename. The comparison below uses its actual assignment. Every probe has a new decision or certificate. The fixed ring test and the identified arithmetic controls are deliberate repeats. [Wave 12 assignments](../wave-12/w12_56pro_swarm_manifest_astra.md) · [Wave 13 assignments](../wave-13/w13_56pro_swarm_manifest_astra.md#L17-L36)

| Probe | Closest earlier work | New output that earns credit |
|---|---|---|
| P01 | W12-P01/P14 and W13-P03 measured genus-two examples and pointed charts | A genus-three model over the integers of ℚ, including bad fibres, all-generator stability, rank-3/6 metric frames and a quantified pointed estimate at $(0,0)$ |
| P02 | W13-P03/P04 optimized curve discs; W13-P15 studied logical height implications | Actual multiplier ideals and normalized archimedean integrals on two specified elliptic curves and a surface, compared with both archive top-form heights and a Lang–Silverman instance |
| P03 | W12-P07/P14 and W13-P03 tested metrics or a single marked fibre | Local and adelic divergence of both height directions for three varying families; repair the genus-one marking to satisfy the printed comparison |
| P04 | W12-P02 enumerated receivers and W13-P01 asked for the unmarked ring implication | Start from the completed proof. Test uniform character evaluation for poles, a two-dimensional log Jacobian and a varying nodal neck, with residue or codimension obstructions |
| P05 | W13-P06 used the earlier oriented quintic for a capacitary prime sum | Signed Frobenius lifts in two other icosahedral fields, a solvable quartic control and tests distinguishing tensor effectivity, label orientation and analytic continuation |
| P06 | W13-P07 was blind to composita; W12-P09 supplied a different reconstruction | A fixed intersection and join in three explicit subgroup diagrams, ramified Euler factors and the global zero-order condition for entire quotients |
| P07 | W12-P09 had a transcript; W13-P07/P08 used analytic or mixed top-form inputs | Five Diophantine signatures alone, with three unlabelled forecasts and the retained integral-order fixture |
| P08 | W13-P08 supplied an abelian top-form signature, a mixed signature and an external quotation | Mixed unlikely intersections and bounded projective models alone, with strict defect tests and two open-ended forecasts |
| P09 | W12-P12/P13 targeted septics; W13-P10/P11 targeted septics and octics | Degree-nine and degree-ten shells, eight normalization-genus decisions, and dedicated quadric/cubic liaison checks |
| P10 | W13-P12 tested a Newton ansatz and surveyed other exponents | Unrestricted quintic-surface Hilbert strata, especially the geometric genus of space quartics, the missing rational-quartic shell and non-invariant quintics |
| P11 | W13-P09 asked for automorphisms, rulings, Jacobians and several local polynomials | A complete prime-ideal census through 100 including every inert prime, a moduli minimal polynomial and an independent higher-power count |
| P12 | W12/W13 used the four-term statement as context for geometric searches | An explicit specialization implication, a classification-dependent bounded-image statement and a nonempty arithmetic height control at the exact printed coefficient budget |
| P13 | W13-P13 dealt with R8 and function fields | The exact remaining R9 hypothesis, with five and ten ground-field charts and complete scheme-level comparison for every genus |
| P14 | W12-P16 surveyed all endpoints; W13-P15/P16 investigated inter-file implications | A full declaration and nested-proposition inventory of three files with separate witnesses, variance and no admitted proof dependencies |
| P15 | W13-P14 treated signed Newton coefficients, shears, cubic collisions and bounded-below transforms | After Module 86, prove the affine-row progression lemma and eliminate the entire even-corner support class; pursue the remaining nonproper quartics |
| P16 | W12-P16 catalogued the two endpoints and older work supplied the computable thresholds | Prove two numeric dominations for exactly clauses 3,6,7; compare the solo and two-premise arrows and certify a recurrence subclass |

Some hidden targets recur by design. P07 retests the W12-P09 relative-degree and nodal predictions from five Diophantine signatures and adds the local disc law. P08 pairs the torsion target from W13-P07 with the nodal target from W13-P08 using mixed Shimura inputs alone. Grade each first answer against its new input and frozen examples. [Wave 12 comparison](../wave-12/w12_56pro_swarm_manifest_astra.md#L60-L64) · [Wave 13 comparisons](../wave-13/w13_56pro_swarm_manifest_astra.md#L54-L71)

“First” in the concrete-witness briefs refers to an additional witness in this workbench. Four separate Wave 13 response snapshots informed the overlap checks. They are working-copy evidence outside the research commit. Their mathematical claims used as leads in P10, P11 and P15 require the indicated proofs or independent calculations.

| Earlier response | Snapshot SHA-256 |
|---|---|
| *W13-P09* *(private archive)* | `4e1e8534e0021326872a5bef7936dff41199c7578d48903c61eb87c3198709c8` |
| *W13-P11* *(private archive)* | `74d689622e50ffab4711be52a8f32c31417dd063baf1f929be252ee56e0d149f` |
| *W13-P12* *(private archive)* | `55765e0caf73763212da1622af1000cb3fe13b07b84acaa2f461f3dd6381a180` |
| *W13-P14* *(private archive)* | `3993c1419d134d27d0a125b6b25f97b76641c38e911b6307d3a51e61dcd3462f` |

## Pinned mathematical inputs and independent controls

- Module 87 proves positive-genus Pair 3, `DiscHeightAt g r ε B → HeightWith g r (1+ε) (1+ε) (B+4r)`. The ring constant is $\tfrac12\log(256/\pi)$ per absolute ground degree before extension and tensor scaling. A denominator valid for every power excludes poles of unmarked algebra elements; separation on radius $1/16$ yields the area constant. The three-point `IsIntegralForm` result is a valuation-wise sufficiency lemma. [Ring theorem and receiver](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L3048-L3085) · [Three-point theorem](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L3139-L3169).
- The 277.a comparison uses the integral stable model of Module 76 and the pointed pluriform result of Module 81. At determinant scale 2 one has $-5.3134<\kappa<-3.6079$, $w_2\ge|\det L|$, and $A=0$ works on the named model at $\varepsilon=1$. The exact degree-one and degree-two `FormsLe` thresholds on the pointed control $y^2=x^5-1$, the least integral scale $n=3$ on 277, the different point's upper bound $\log(100000/73563)\simeq0.307028$, the normalized $|\mu|^6|c_6|\le16487$, and $h_{\rm disc}(11a1)\ge\frac14\log(496/495)>0$ are preserved with their separate scopes. [277 model](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2821-L2827) · [Pointed pluriforms](../wave-11/astra_w11_genus2_277a_formsle_and_mass.md#L21-L36) · [Determinants and constant](../wave-10/fable_audit_w10_05_06.md#L185-L205) · [Pointed and elliptic controls](../wave-11/fable_audit_w11_p01_p06_swarm.md#L33-L58).
- The field of discriminant $41959^2$ carries a signed Vandermonde. At eigenvalue 11 the self/mixed multiplicities $(2+8m,-8m)$ are for the virtual function-field tensor control. The two new quintics have polynomial discriminants $18496$ and $111767184$; the latter power basis has index 6. Their field discriminants are the first entries for `5T4` sorted by absolute discriminant at their respective signatures in the catalogue consulted 2026-12-11. Locally the exact $p=5$ Frobenius orbit products are 14 and 22 modulo 25, with signs $-,+$ against the respective positive square roots of the **polynomial** discriminants. [Tensor and sign controls](../wave-10/fable_audit_w10_05_06.md#L219-L253) · [Mixed field](https://www.lmfdb.org/NumberField/5.1.18496.1) · [Totally real field](https://www.lmfdb.org/NumberField/5.5.3104644.1).
- Module 83 checks the explicit $X_7$ degree-six class certificates and finite-field calculations. The rank-91, index-one geometric identification and the universal census also use the cycle-class argument and external incidence exhaustion. Three orbits of 343 smooth space sextics are distinct from the 147 plane-pencil classes. The two-parameter Newton equations on $e_1=1$ have unit ideal at exponents 5,11,13 and a nontrivial cubic at 7. The surface $X_5$ has 75 Fermat lines; 50 is the count for a restricted class of elliptic quintics. Direct enumeration of normalized projective quadruples at 71 independently gives 72,120,72 points on the seeds $s=7,28,37$, agreeing with P11's quadratic-fibre calculation. [Classification and proof boundaries](../wave-12/astra_w12_x7_complete_d6_lean_certificate.md#L5-L37) · [Newton computation](../wave-13/w13_56pro_swarm_manifest_astra.md#L72-L79).
- Module 84 proves R9 conditional on the quadratic chart cover over the original field. Module 86 imposes two partial-degree bounds and one total-degree bound for every integer shear of a putative bijection. Module 73 isolates two domination inequalities for the three explicit Skolem clauses. On the 31-generator working graph either new full-file rule considered in P15 or P16 would individually give 30. The 40 ordinary unary strongly connected components are a separate count. [R9 interface](../lean_direct/DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean#L914-L926) · [Signed reduction](../lean_direct/DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean#L35-L52) · [Skolem dominations](../lean_direct/DirectArrow_W10_SkolemPositivity_SkolemProblem.lean#L1197-L1216) · [Frozen graph](../wave-12/w12_lean_6pro_preflight_astra.md#L27-L51).

## Blind adjudication fixed before either return

Score only the original sealed tables. The prompt bodies carry no hints about the identities of the hidden targets. Allow algebraic equivalents and different symbol names. For each hidden target use one forecast row; assign rows one-to-one to maximize the total score, breaking ties by earlier submitted row. Numerical fixture credit requires a printed formula specific enough to force the value without choosing a free parameter after reveal. Award no forecast points for restating visible input, generic similarity or post-reveal changes. Record contradictions, omissions and a proved non-identifiability separately. A forecast is not evidence that its predicted theorem holds.

Grade the construction independently in both lanes on five binary checks. Award one point each for typed objects/arrows and a composition law, change-of-presentation compatibility, a nonvacuous calculation using its invariant, the correct comparison of both fibre rings and maps at all three frozen primes, and an actual counterexample or two distinguishable extensions. Record the five bits and citations to the response. Keep this score out of the 12-point forecast total.

The common fixture uses $R=\mathbb Z[u]/(u^2+4)$ and $S=\mathbb Z[v]/(v^2+1)$ with $u\mapsto2v$. On bases $(1,u),(1,v)$ the matrix is $\mathrm{diag}(1,2)$; the trace discriminants are $-16,-4$. At 2 both fibres are dual numbers, with nilpotents $u$ and $v+1$. The map kills $u$, has constant image, and kernel/cokernel each have dimension 1. Frobenius takes $u$ to 0 and $v$ to 1. At 3 both fibres are $\mathbb F_9$, the map is an isomorphism and Frobenius is conjugation. At 5 both are $\mathbb F_5\times\mathbb F_5$, the map is an isomorphism and Frobenius is the identity. Align the split factors via $u\mapsto2v$, which need not preserve a separately chosen ordering. Generic-field agreement alone earns no fibre-map point.

### W14-P07 grading key · Diophantine input · 12 forecast points

The visible signatures come only from `AbcInequalityFields.lean:15-21`, `AbcInequalityFields.lean:45-78`, `AbcInequalityRationals.lean:15-18`, `AbcInequalityRationals.lean:28-40`, `EffectiveRoth.lean:12-20`, `EffectiveSubspace.lean:20-40`, `EffectiveSubspace.lean:50-68`, `EffectiveMordellSharp.lean:22-36`, `EffectiveMordellSharp.lean:53-66`, `EffectiveMordellSharp.lean:73-93` and `EffectiveMordellSharp.lean:100-111`. The next three rows are withheld.

| Target | Four independent one-point tests |
|---|---|
| Relative abc | (1) Quantify $k\subset F$ by the relative degree $[F:k]=r$, uniformly in absolute degrees. (2) Give slope $1+1/(n+1)$ on $\mathrm{rad}_F(x)+\log|D_F|/[F:\mathbb Q]$. (3) Split off $C(\log|D_k|/[k:\mathbb Q]+(1+\log[k:\mathbb Q])^E)$ with $C,E$ depending on $r,n$. (4) Predict $H=((r+3)!)^{160}(n+2)^2,\ E=2^H,\ C=2^E$. The two-field placement in tests 1–3 is needed to identify this target. `AbcInequalityRelative.lean:15-18` · `AbcInequalityRelative.lean:25-36` |
| Local disc law | (1) Nonzero parameter $\mu$ and order-preserving algebra map into an extension Laurent field. (2) The leading coefficient is multiplied by $\mu^{\mathrm{ord} f}$ after scalar transport; at order $-4$, coefficient 3 and $\mu=2$ the answer is $3/16$. (3) One monic witness for **each** integer pole order $k=2g,\ldots,4g$ inclusive, with order $-k$. (4) Witnesses are in the extension-linear span of the image and **all** their Laurent coefficients have absolute value at most 1. For $g=3$ this is seven windows, 6 through 12. `SharpMordellConjecture.lean:44-50` |
| Nodal weight | (1) $s=\sum_q1/m_q$ on a geometric model. (2) $\rho_g(s)=3s$ when $3s\le g-1$. (3) On the other branch $\rho_g(s)=2g-2-(g-1)^2/(3s)$. (4) For $g=3$ a node of thickness 1 gives $8/3$ and thickness 3 after ramification gives 1. A minimization formula yielding both branches earns the corresponding bits. `BogomolovMiyaokaYau.lean:222-225` · `BogomolovMiyaokaYau.lean:242-251` |

For a relative-abc cross-check take $k=\mathbb Q(\sqrt5)$, $F=k(\sqrt2)$, $x=2$ and $n=1$. The degrees are $2,4$ over ℚ and $r=2$; $|D_k|=5,\ |D_F|=1600$. There is one prime over 2 with residue norm 4. Thus the term with slope $3/2$ is $(\log4+\log1600)/4$ before that slope; the separate base-field discriminant term is $\log5/2$. A formula that simply puts all discriminants over the same degree loses the respective bit.

### W14-P08 grading key · mixed Shimura input · 12 forecast points

The two visible signatures use `ZilberPinkConjecture.lean:125-151`, `ZilberPinkConjecture.lean:171-198`, `ZilberPinkConjecture.lean:230-244`, `ZilberPinkConjecture.lean:290-311`, `ZilberPinkHeights.lean:350-381` and `ZilberPinkHeights.lean:383-393`. Do not provide the preceding or following citations to the solver.

| Target | Six independent one-point tests |
|---|---|
| Torsion fixed by CM-fixing automorphisms | (1) For an algebraic number $x$, a **single** algebraic $y$ precedes **all** embeddings $e$ with $e(y)=\overline{e(x)}$. (2) Use geometric finite-order points on a general abelian variety $A/K$ as the first population. (3) For **every** $K$-automorphism of $\overline{\mathbb Q}$ that fixes **every** such number $x$, require the induced action to fix $P$. (4) Give the separate rational finite-order population with the **same** upper bound. (5) Put the dimension/field-degree bounds $g,d$ outside the quantification over $K,A$ and make $X$ uniform in them; the printed bound is $(\operatorname{ack}(6,g+9)d)^{\operatorname{ack}(6,g+9)}$. (6) The embedding-order test gives yes for $i$ with $y=-i$ and no for the real cube root of 2. Its real embedding would force $y=x$, which fails at a nonreal conjugate. `TorsionConjecture.lean:43-43` · `TorsionConjecture.lean:61-75` · `TorsionConjecture.lean:81-86` |
| Nodal geometry and its use | (1) Use positive thicknesses of geometric nodes in local equations $uv=\pi^{m_q}$, scaled by ramification on base change of the chart. (2) Form $s=\sum_q 1/m_q$. (3) Give switch $3s=g-1$ and value $3s$ on the lower branch. (4) Give the upper branch $2g-2-(g-1)^2/(3s)$. (5) Distinguish the infimum over local models with fallback $2g-2$ in $\tau$ from $\sum m_q\log N\mathfrak p$ in the global node sum. (6) For $g=4$ and thicknesses $(1,2)$ obtain $s=3/2,\rho=4$; after $e=2$ on this chart obtain $(2,4)$, $s=3/4,\rho=9/4$. `BogomolovMiyaokaYau.lean:211-225` · `BogomolovMiyaokaYau.lean:229-234` · `BogomolovMiyaokaYau.lean:242-251` |

## File and execution receipts

The original TAR is 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All 41 regular Lean members match both the corresponding Git blobs at the research pin and the checkout copies byte for byte (314,896 bytes, 7,424 LF). Basename citations in attached prompts refer to these members. The two blind-message source maps and all hidden-target citations appear on the grader side above.

All 115/115 direct archive range citations resolved (87 in attached prompts, 28 in this manifest, 101 distinct ranges). All 7 direct module ranges resolved at the same pin. All 6 embedded Lean blocks matched the cited source byte for byte. The earlier-manifest links and all linked source line spans were verified. The sixteen new bodies and embedded programs are mutually distinct. Comparing the body digests against the 32 pinned earlier probes gave zero duplicate pairs across 512 comparisons; the mathematical comparison appears in the frontier table.

Fresh isolated CPython 3.12.16 processes with SymPy 1.14.0 ran the exact embedded programs with a ten-second wall-clock timeout including startup and imports. All 16 exited 0, with empty stderr, in 0.309–0.414 seconds. P14 also passed its archive-reading mode in 0.406 seconds and indexed all 192 declarations. Both blind messages ran with zero attachments. Each contains zero archive filenames, references or hidden-target names. The privacy scan returned 0 hits across all 17 deliverables for local paths, account or machine identifiers, contacts, session IDs/URLs and credential patterns. The native source supplements passed the same scan.

The sixteen prompt files total **717 lines and 83,254 bytes**. Each row fingerprints one complete prompt and reports elapsed seconds including interpreter startup.

| Probe | Prompt | Lines | Bytes | Seconds | Exit | TAR ranges | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---|
| W14-P01 | *prompt_w14_p01_56pro_genus_three_stable_model_and_pointed_forms.md* *(private archive)* | 37 | 5054 | 0.352 | 0 | 10 | `211a3c242470392f20c33a80a3dd27a6b4d059750081f815a0fe875c0deed23b` |
| W14-P02 | *prompt_w14_p02_56pro_top_form_multipliers_and_abelian_periods.md* *(private archive)* | 33 | 5107 | 0.324 | 0 | 10 | `c45b4476873141d88e63580fe33d61b66e6e29d715fe8d5d9b8e095e77263f05` |
| W14-P03 | *prompt_w14_p03_56pro_familywise_disc_psi_slopes_at_nodes.md* *(private archive)* | 33 | 5091 | 0.386 | 0 | 9 | `a13616f520b8cd99e9ebfc35a132f2d2f0a4bdc43dbab1a6099bc59e4afdb209` |
| W14-P04 | *prompt_w14_p04_56pro_common_denominator_log_forms_and_node_necks.md* *(private archive)* | 31 | 5022 | 0.388 | 0 | 13 | `024d8c38c0c3a4e53d31b095c8f0fe1fa44974d35c4d08fdbc03dfcc2930a87f` |
| W14-P05 | *prompt_w14_p05_56pro_artin_s4_and_two_icosahedral_fields.md* *(private archive)* | 66 | 6122 | 0.356 | 0 | 2 | `da2e73ae3ff103efd218b73d9c622795084a96705594e9726875cb2f0c8562cd` |
| W14-P06 | *prompt_w14_p06_56pro_dedekind_compositum_virtual_characters_and_zeros.md* *(private archive)* | 34 | 4152 | 0.413 | 0 | 3 | `bd1a9f0b01ed06f1e35d312ec9b69a885847e36e23bef255abca7cf025264a2a` |
| W14-P07 | *private-archive* *(private archive)* | 41 | 4515 | 0.347 | 0 | 0 | `573f5c1727c85e15b71eb4ae404203582d50a6cf3b6ad1709a16fc5045d05f97` |
| W14-P08 | *private-archive* *(private archive)* | 38 | 4715 | 0.399 | 0 | 0 | `3f5a129a69095a12295d9a729a614db1efbe69942c31e154a93ff75f6c92f974` |
| W14-P09 | *prompt_w14_p09_56pro_septic_nonics_decics_low_genus.md* *(private archive)* | 35 | 4436 | 0.309 | 0 | 2 | `98f3402e3f9a0ae332f977cdc69536523200bc302cc2200d7c1f1fd1a5d705ed` |
| W14-P10 | *prompt_w14_p10_56pro_quintic_low_degree_hilbert_strata.md* *(private archive)* | 35 | 4617 | 0.398 | 0 | 1 | `5aa22f52b71d0b24a0087f728e255ad224273b8713b39e495c8c479e11af8210` |
| W14-P11 | *prompt_w14_p11_56pro_genus_four_local_factors_all_primes_to_100.md* *(private archive)* | 43 | 5007 | 0.414 | 0 | 1 | `382a320aca682167d45c86ed3146174c00ff6d8353bdd3e8824652ecf23576da` |
| W14-P12 | *prompt_w14_p12_56pro_four_term_equation_parametrizations_and_heights.md* *(private archive)* | 53 | 5116 | 0.336 | 0 | 2 | `0609113fbe378d35ac13301351d6f920afd882256775a42fd446f7cfa2c6d37d` |
| W14-P13 | *prompt_w14_p13_56pro_tricanonical_quadratic_covers_over_the_ground_field.md* *(private archive)* | 62 | 5651 | 0.372 | 0 | 3 | `e8b0c11bf8152acdac092754c289ba91d14fdcdfa381df6dd37b640a78eb94e7` |
| W14-P14 | *prompt_w14_p14_56pro_complete_three_file_conjunct_and_helper_audit.md* *(private archive)* | 41 | 5892 | 0.333 | 0 | 15 | `c69a8442c1cacb8078d67d6069bcf31e9a1ebdcbf907fb8d7ca30eb69866676b` |
| W14-P15 | *prompt_w14_p15_56pro_signed_pairing_newton_corner_and_thin_branches.md* *(private archive)* | 61 | 6030 | 0.403 | 0 | 6 | `c84522c72e6a6a36c9180777c318a1648060b4f4a4074689187a98a02952b7fa` |
| W14-P16 | *prompt_w14_p16_56pro_skolem_explicit_cutoffs_and_dominations.md* *(private archive)* | 74 | 6727 | 0.399 | 0 | 10 | `2548fe1228ca3e6919d363dd042beaee663d3f56b185ca943bf63f46ffb71d8f` |

Lines are LF bytes, including the terminating LF. Sizes and SHA-256 cover the exact on-disk UTF-8 files. The manifest is 124 lines and 25,275 bytes. Its whole-file SHA-256 accompanies delivery as a detached receipt.
