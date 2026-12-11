# Independent Cross-Family Audit: Wave 12 `5.6 Pro` Swarm Batch C (`W12-P04`, `W12-P16`)

**Auditor:** Fable 5.2 (max), independent cross-family pure-mathematics auditor (`fable-w12-swarm-c`).
**Audit pin:** `c0468b74e8d9b8104910eac7bf65b8a9ff6e0ce4`. The branch advanced concurrently, to `32181eb730a8447ed46a2eaac8a2146433635448` at the last check, 18 commits after the pin. None of those commits changes the two prompts, the archive or the Wave 11 baseline, and none audits either probe. Two audits among them bear on P04 and are named under the baselines. The two Lean modules added after the pin prove none of the targets ranked in section 2. The two responses are untracked files, bound below by size and SHA-256.
**Verifier:** [fable_audit_w12_p04_p16_check.py](../checks/fable_audit_w12_p04_p16_check.py), SHA-256 `8be661fa2a158ac322a5fe644dcf95b64ba2fe51b061911975df5c85ffd0833f` (`88,586` B, `1,732` lines, `152` `require` call sites, `10` mutation controls, no `assert`). All nine stages exit `0` in **`0.23 s`** ([section 6](#6-verifier-execution-and-receipts)).
**Rule:** every claim is judged on mathematical validity and independent recomputation. Neither certificate bundle was collected (six attachment links in P04, two in P16), so nothing below relies on them. No Lean build was run in this audit. Existing Lean theorems are cited by their signatures.
**Baselines:** the Wave 11 audit row K11 ([$5/4$ on $E_0$ and $7/8$ on $y^2=x^3-x$](../wave-11/fable_audit_w11_03_04.md#L120-L120)), its remark on the law $(f_2+2)/8$ ([two-point fit](../wave-11/fable_audit_w11_03_04.md#L248-L248)), the Gate-B #26 audit with a [machine-checked table of six witnesses for $7/8$](astra_gateb26_audit_fable_m82_smoothcurve.md#L80-L98), and the controls of the P16 prompt (41 statements, 40 components, 32 generators before W11-01). Two audits later than the pin are baselines as well. The Swarm A audit of this wave proves the slope $1/4$ of $y^2=x^3+1$ at $3$ and refutes $(f+2)/8$ on a tame fibre at $5$ ([its N1](fable_audit_w12_p01_p08_swarm.md#L34-L36)); the wiki records both. An external-repository audit tests the Swan law on the three curves known until then ([its table](../wave-15r/opus55_ext_repos_audit_josebrox_cghart_grogan.md#L136-L140)). At clause level the baseline is the Wave 5 deep audit, which already has [`SlopeSharp`](../wave-05/fable_remaining_archive_deep_audit.md#L188-L188), the [regulator clause](../wave-05/fable_remaining_archive_deep_audit.md#L225-L225), [`Szpiro → Count`](../wave-05/fable_remaining_archive_deep_audit.md#L282-L282) and a [list of what Lean lacks](../wave-05/fable_remaining_archive_deep_audit.md#L438-L438).

Evidence classes: **exact** means integer or rational arithmetic in the verifier. **numeric** means 30-digit `mpmath` or floating point in the verifier. **derived** means a paper argument checked by hand whose arithmetic is in the verifier. **read** means compared with the archive text or with a Lean signature. **not certified** means a proof sketch that was read and not checked against the literal archive predicate.

---

## 1. Master verdict table

| Probe | Response (bytes, SHA-256) | Verdict | Result |
|---|---|---|---|
| ***W12-P04* *(private archive)*** wild defect at $2$ and $3$ on 18 elliptic models | `8,721` B `28226d466a1b888682db8efbcd89edaa025e1d9ea4463e826be56b99092f807d` | **`VERIFIED`**; three statements **`QUALIFIED`**; five cells stay `OPEN` as P04 says | All six slopes and thresholds are exact: $5/4,\ 7/8,\ 2/3,\ 1/3,\ 5/6,\ 1/4$. Both directions are machine-checked here, the lower bounds on explicit valuations and the upper bounds on finite case trees. The values $5/4$, $7/8$ and $1/4$ at $3$ were known and are confirmed; $2/3$, $1/3$ and $5/6$ are new. |
| ***W12-P16* *(private archive)*** unconditional leaves of the 41 archive statements | `45,863` B `ec65b1e1ea84baa0c111843a8e03a56d9b17c29226abe5eaa766fb42db8cdaa2` | Graph and computations **`VERIFIED`**; one verdict **`REFUTED`**; one **`QUALIFIED`**; the geometric leaves **not certified** | 41 statements, 40 components, 31 generators, 31 drop certificates: confirmed. P16's refutation of the slope route is wrong: `SlopeSharp` holds, as the Wave 5 audit and the wiki already record. `SerreUniformity` survives only for quadratic fields. Sixteen of P16's leaves already exist as Lean theorems. Six further targets are ranked in section 2. |

Prompt digests: [P04](web_ui_prompts/prompt_w12_p04_56pro_wild_defect_p2_p3_elliptic_sweep.md) `0e56bd378f465eeddd81a66d428bfa120d0c2f6491c6ad4832c9eb1585412082`, [P16](web_ui_prompts/prompt_w12_p16_56pro_archive_unconditional_leaves_harvest.md) `df8131a98dcc8c552487c1a07ae52fc6ba16810ed31a7d1161f4703b266b0689`. The verifier binds 22 literal anchors in P04 and 29 in P16, and the 41 archive files with their 7,424 lines. [Custody stage](../checks/fable_audit_w12_p04_p16_check.py#L169-L202)

---

## 2. Ranked Lean targets from W12-P16

A target is ranked when it is absent from the Lean modules of the repository, removes a clause from a statement, and needs only elementary lemmas next to theorems that already exist there. The search covered every declaration signature in `attacks/lean_direct/` at the head named above.

### 2.1 Immediately formalizable

| Rank | Target | Source | Proof | Existing Lean support | Effect |
|---:|---|---|---|---|---|
| **1** | `LargeImageAbove (2 ^ 2 ^ 2 ^ 20)` implies [`SerreUniformity`](../../statements_only/statements_only/SerreUniformityQuestion.lean#L67-L77) for every field with `3 ≤ finrank ℚ F` | this audit; *P16 keeps the whole clause* *(private archive)* | For $d\ge3$, $2^{20}+4d\le252500\cdot2^d+8$, so $2^{2^{2^{20}}}d^4$ is below the Serre threshold. The hypothesis $p\nmid\operatorname{disc}F$ selects the `Full` branch. | [`serre_largeImageAbove_implies_strongUniformity`](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1160-L1179) has the same body; the private lemma [`serre_threshold_le`](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L618-L635) is the model for the one new inequality | `SerreUniformity` shrinks to fields of degree at most $2$ |
| **2** | `AbcInequalityFields.Statement ↔ SharpInequalityFixedDegree ∧ InequalityFixedDegree` | *P16 section 2* *(private archive)*; derived before in a [Gate-B scratch check](../wave-04L/gateb_lean_audit_w4Le_astra.md#L120-L120), stored in no module | At $d=0$ [`SharpInequalityAt`](../../statements_only/statements_only/AbcInequalityFields.lean#L45-L47) is vacuous, since it assumes `finrank ℚ F = d`. For $d\ge1$ the constant comparison is proved. | [`abcFields_fixedDegree_implies_allDegrees_at_d`](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L893-L916) | deletes `SharpInequalityAllDegrees` from the [statement](../../statements_only/statements_only/AbcInequalityFields.lean#L82-L85) |
| **3** | `ExplicitWith vojtaConst → AckermannBounds`, hence `EffectiveFaltingsCosets.Statement ↔ ExplicitWith vojtaConst ∧ CutOutInWeight` | *P16 section 4.2* *(private archive)*; a [Gate-B scratch check](../wave-05/gateb_lean_audit_uncond_r8r9_astra.md#L47-L47) has the statement with the row-18 `CosetListWith` still kept | [`CosetListWith`](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L248-L260) is monotone in both bounds: `AlgOfSize` is monotone, `boundaryCount` is a sum of logarithms of norms, and $1+\log\lvert\operatorname{disc}F\rvert>0$. Insert the domination at $j=6$. The other conjunct is the same at $j=5$, or follows from `CutOutInWeight`. | [`effectiveFaltingsCosets_ackermann_conjunct`](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1384-L1418), [`effectiveFaltingsCosets_cutOutInWeight_implies_offCosets`](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L330-L338) | deletes [`AckermannBounds`](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L420-L422) |
| **4** | `BogomolovMiyaokaYau.Statement ↔` its first six conjuncts, with `ComputableBounds` cut to the two $\tau$ inequalities | *P16 section 4.4* *(private archive)* | Assembly only. `ComputableBounds` has $\varepsilon\ge1/(n+1)>0$ and $g\ge2$, the hypotheses of the core theorem. | [`globalModel277`](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2825-L2826), [`bmy_boundsWith_iff_core`](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1201-L1287) | deletes `GlobalModel` and two of four inequalities from the [statement](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L320-L327) |
| **5** | [`SerreUniformityRatAbove (2 ^ 2 ^ 161)`](../../statements_only/statements_only/SerreUniformityQuestion.lean#L87-L96) implies `SerreUniformity` for every field with `finrank ℚ F = 1` | this audit | $2^{2^{161}}$ is below $2^{2^{505008}}\cdot2^{120}$. Transport the curve, the torsion embedding and the automorphisms along $F\simeq\mathbb Q$ and an isomorphism of algebraic closures. | none; the transport is the whole work | with rank 1, `SerreUniformity` shrinks to **quadratic fields** |
| **6** | Class groups with five different constants: if $C_U\le C_D$ and $C_M\le C_N$ pointwise, the five counting clauses are equivalent to three | *P16 section 4.1* *(private archive)* | The two existing arguments followed by monotonicity of `AtMost` | [`classGroups_allCountsWith_iff_three`](../lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean#L83-L90) is the equal-constant case | a generalization; no clause of the archive is removed |

Ranks 1 to 4 are short: each needs one inequality or one monotonicity lemma and then existing theorems. Rank 1 is first because it is the only one that cuts a clause P16 lists as irreducible.

### 2.2 One classical input missing

The first three rows are in the Wave 5 audit as derived results without Lean proofs. P16 rediscovers the first two and contradicts the third.

| Target | Source | Missing input | Checked here |
|---|---|---|---|
| Hypersurface `Szpiro` implies `Count` in `ShafarevichVarieties` | *P16 section 4.10* *(private archive)*; [Wave 5](../wave-05/fable_remaining_archive_deep_audit.md#L282-L282) | An explicit count of the elements of a number field of bounded height. Mahler's measure and the coefficients of the minimal polynomial give $\log\#\{x\in K:h(x)\le H\}\le(d_K+1)(H+d_K+2)$. | **derived**; the exponent $G_1(k)=G(k)+k+2$ on a grid, **exact** |
| Regulator clause of [`OverGround`](../../statements_only/statements_only/LangSilvermanConjecture.lean#L370-L372) from the sublevel clause and `HeightGap` | *P16 section 4.8* *(private archive)*; [Wave 5](../wave-05/fable_remaining_archive_deep_audit.md#L225-L225) | (a) The limit in [`canon`](../../statements_only/statements_only/LangSilvermanConjecture.lean#L330-L333) exists and is a quadratic form, so that `reg` is its Gram determinant (Néron and Tate). (b) Minkowski's second theorem. | The constant: $4^r\Gamma(r/2+1)^2\pi^{-r}\le r^r$ for $r\le79$ (**numeric**) and for all $r$ (**derived**: equality at $r=1$, and $\Gamma(x+1)\le x^x$ for $x\ge1$). P16 does not mention input (a); the Wave 5 audit names it. Even $r=1$ needs it. |
| `SlopeSharp` in `HeightConjecture` | [Wave 5](../wave-05/fable_remaining_archive_deep_audit.md#L188-L188); Q1 below | The comparison of the stable Faltings height of an elliptic curve with $h(j)/12$, additivity on products, invariance under base change | arithmetic of the family, **exact** |
| `StableNeronHeightWith` from `StableHeightWith` and `DegreeIsStable`; `BombieriLangWith → BombieriLang` | *P16 section 4.7* *(private archive)*, *section 4.6* *(private archive)* | semistable reduction and Néron models; Northcott on finitely many charts | **not certified** |

### 2.3 Geometric leaves, not ranked

`FiniteBad`, `SplittingProperties`, `PsiFibre` and `Complete` of Sharp Mordell (*lines 353–474* *(private archive)*), the five structural clauses of BMY other than `GlobalModel` (*lines 506–559* *(private archive)*), `AdditionLawsExist` (*lines 304–324* *(private archive)*), `AllVarietiesOccurInFamilies` and `DegreeIsStable` (*lines 818–851* *(private archive)*). Each is a paragraph of standard algebraic geometry. None was checked against the literal predicate, and none is close to Mathlib. In Lean these clauses occur only as hypotheses, for example in [`sharpMordell_statement_iff_reduced_core`](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L568-L577). `PlaneGenus` is in the same class: the repository reduces it ([`planeGenus_iff_realization_and_comparison`](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L1062-L1095)) and has the paper proof under rule R8. The Wave 5 audit already reads `RankEq`, `FibreIdentities` and the height conjuncts as classical ([BMY](../wave-05/fable_remaining_archive_deep_audit.md#L240-L240), [heights](../wave-05/fable_remaining_archive_deep_audit.md#L178-L184)). The sketches for the other leaves are new in P16. The Wave 14 Swarm B audit, later than the pin, judges `DegreeIsStable` and `AllVarietiesOccurInFamilies` in the same way: proved on paper only and not Lean-immediate ([its line 152](../wave-14/opus_audit_w14_p09_p16_swarm.md#L152-L152)).

### 2.4 Already in Lean: nothing to do

P16 had the archive and its prompt, not the Lean modules. Sixteen of its leaves agree with existing theorems and bring no new saving. Where P16 does not mark them as existing, they are independent rediscoveries.

| P16 leaf | Existing theorem |
|---|---|
| fixed-degree abc constant below the all-degrees constant, $d\ge1$ | [`abcFields_fixedDegree_implies_allDegrees_at_d`](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L893-L916) |
| `LargeImageAbove → StrongUniformity` | [`serre_largeImageAbove_implies_strongUniformity`](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1160-L1179) |
| both `CMFieldProperties` clauses; `TorsionConjecture.Statement ↔ Torsion` | [`torsion_cmFieldProperties`](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L662-L679), [`torsion_statement_iff`](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L682-L683) |
| `LogFormsAreDivisorial` | [`logFormsAreDivisorial`](../lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean#L151-L220) |
| BMY `GlobalModel`; four bounds to two | [`globalModel277`](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2825-L2826), [`bmy_boundsWith_iff_core`](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1201-L1287) |
| jump computability; the Ackermann domination | [`effectiveFaltingsCosets_jump_computable`](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L278-L282), [`effectiveFaltingsCosets_ackermann_conjunct`](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1384-L1418) |
| first `OverGround` clause from the second | [`langSilverman_statement_iff_core`](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1006-L1015) |
| `SizedDataExist`; Szpiro `ConstantComputable`; Skolem computability | [`sizedDataExist_unconditional`](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean#L169-L192), [`szpiroConjecture_constantComputable`](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L324-L326), [`skolem_computable_unconditional`](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1003-L1004) |
| Sharp Mordell computability subclauses | [`sharpMordell_computable_nestedBound`](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L538-L551) |
| class groups, ten clauses to three | [`classGroups_statement_iff_three_leaves`](../lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean#L196-L211) |
| `ThreeSets → ManyTerms` | [`erdosSzemeredi_threeSets_implies_manyTerms`](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L327-L496) |

P16 itself marks the last two rows and its Skolem, Vojta and Zilber–Pink reductions as existing.

---

## 3. Harvest

### H1. Six exact wild and tame cells (P04, verified in both directions; **exact** with one **derived** step)

Write $k_p(m)$ for the least $k$ with $p^k\omega^m$ integral in the archive sense and $\lambda_p$ for its slope. Then $k_p(m)=\lceil\lambda_pm\rceil$ with

| Cell | Type | $v(\Delta)$, $f$, Swan | $\lambda_p$ | $e$ of the obstruction | $k_p(1),\dots,k_p(8)$ |
|---|---|---|---:|---:|---|
| $E_0:y^2=x^3-2x$ at $2$ | III | $9,\ 8,\ 6$ | $5/4$ | $4$ | $2,3,4,5,7,8,9,10$ |
| $y^2=x^3-x$ at $2$ | III | $6,\ 5,\ 3$ | $7/8$ | $8$ | $1,2,3,4,5,6,7,7$ |
| 20a1 at $2$ | IV* | $8,\ 2,\ 0$ | $2/3$ | $3$ | $1,2,2,3,4,4,5,6$ |
| 36a1 at $2$ | IV | $4,\ 2,\ 0$ | $1/3$ | $3$ | $1,1,1,2,2,2,3,3$ |
| 27a1 at $3$ | IV* | $9,\ 3,\ 1$ | $5/6$ | $6$ | $1,2,3,4,5,5,6,7$ |
| 36a1 at $3$ | III | $3,\ 2,\ 0$ | $1/4$ | $4$ | $1,1,1,1,2,2,2,2$ |

**Lower bounds.** For each cell the verifier builds one divisorial valuation $w$ of the function field: MacLane data on $\mathbb Q(x)$ and the quadratic extension by $y$. It checks that the invariant derivation $\delta$ respects the relation, that $w$ is multiplicative and equals half the valuation of the norm on random elements, and that a uniformizer $\pi$ and a unit $\kappa$ whose residue generates the residue field both have rate exactly $\lambda_p$. Then $d\pi$ and $d\kappa$ span the differentials of the valuation ring, so the two rates bound $w(\delta u/u)$ for every $u$; this last step is **derived**. P04's printed values $w(s)=1/2$, $w(\psi)=17/8$, $w(h)=5/4$ on $y^2=x^3-x$, $\nu(2),\nu(t),\nu(q)=4,-3,2$ on $E_0$ and $w(S),w(\Phi),w(V)=4/3,13/3,13/6$ on 27a1 are reproduced. The valuation on $y^2=x^3-x$ is the one of the Wave 11 chart. [Lower stage](../checks/fable_audit_w12_p04_p16_check.py#L644-L720)

**Upper bounds.** Each cell has a finite case tree over the possible values of one or two functions, with 8, 10, 6, 5, 9 and 5 leaves in the order of the table. Every leaf names one rational witness $u$ and proves $w(\delta u/u)\le\lambda_p$ on its whole region from the ultrametric inequality alone, by a small prover for affine inequalities. The statements are linear over an ordered group, so they cover valuations of every rank. [Upper stage](../checks/fable_audit_w12_p04_p16_check.py#L1066-L1123)

**Separation.** On $y^2=x^3-x$ the slope $3/4$ fails first at $m=4$ and the slope $1$ first at $m=8$, as P04 says. Three of the six cells were known. $E_0$ and $y^2=x^3-x$ are Wave 11 K11, and the Gate-B #26 audit has a machine-checked table of six witnesses for $7/8$; P04 needs three. The cell 36a1 at $3$ is the curve $y^2=x^3+1$, whose slope $1/4$ is N1 of the Swarm A audit; P04 uses the same chart and the same two witnesses. The cells 20a1 at $2$, 36a1 at $2$ and 27a1 at $3$ are new.

### H2. The reduction table and three slope laws (P04 and this audit; **exact**)

Tate's algorithm on all 18 models at $2$ and $3$ gives 11 additive, 21 good and 4 multiplicative cells, and the conductors agree with the labels. 32a1 on its own equation is $I_3^*$ at $2$ with $v(\Delta)=12$, $v(c_4)=6$, $f=5$, Swan $3$; the exhaustive search over $u=2$ and $r,s,t$ modulo $64$ confirms that 32a1 and 64a1 are minimal. [Tate stage](../checks/fable_audit_w12_p04_p16_check.py#L383-L452)

| Law | Fits | Fails |
|---|---|---|
| $(v(\Delta)+\mathrm{Sw})/12$, the proposal tested by P04 | $E_0$, 20a1, 36a1 at $2$ and $3$, 27a1 | $y^2=x^3-x$: $3/4$ against $7/8$ |
| $(f_2+2)/8$, the Wave 11 remark | $E_0$, $y^2=x^3-x$ | 20a1 and 36a1 at $2$ ($1/2$ against $2/3$ and $1/3$); among the open wild cells 24a1 ($5/8<2/3$) and 32a1 ($7/8<1$), where it lies below the stable lower bound |
| $v(\Delta)/12$, the stable slope | the three tame cells | every wild cell |

So no law on the table is universal. Two of the failures were known: the external-repository audit records the first law failing on $y^2=x^3-x$, as its law L1, and the Swarm A audit refuted the two-point fit on a tame fibre at $5$. The table adds that the fit fails at $2$ as well, on tame and on wild fibres. The three tame cells have no defect, in line with the conjecture of the Swarm A audit that tame potentially good reduction never has one; 27a1, wild at $3$, has defect $1/12$. For the five open cells the stable lower bounds $v(\Delta)/12$ are $2/3,\ 1,\ 1,\ 2/3,\ 3/4$, as P04 states, and its candidates $3/4,\ 5/4,\ 4/3,\ 13/12,\ 5/4$ are the values of the first law. The lower bounds are **derived**: a valuation of the extended function field restricts to the base. [Laws stage](../checks/fable_audit_w12_p04_p16_check.py#L1129-L1208)

### H3. `SerreUniformity` reduces to quadratic fields (this audit; **exact** arithmetic, **read** against the archive)

For $d=[F:\mathbb Q]\ge3$ the threshold of `LargeImageAbove` multiplied by $d^4$ lies below the threshold of `SerreUniformity`, whose hypothesis $p\nmid\operatorname{disc}F$ then gives full image. For $d=1$ the rational clause applies. Only $d=2$ is left, where P16's near miss is correct: at $\lvert\operatorname{disc}F\rvert=5$ the exponents are $2^{1010008}+240$ against $2^{1048576}+4$. Targets 1 and 5 of section 2 make this a theorem. [Numerics stage](../checks/fable_audit_w12_p04_p16_check.py#L1312-L1425)

### H4. `SlopeSharp` holds: Wave 5 confirmed against P16 (**exact** arithmetic, **derived** conclusion)

See Q1. This is not new: the Wave 5 audit proved it with the same family, and the wiki records it. With P16's own leaves for `DegreeIsStable`, `AllVarietiesOccurInFamilies` and the Néron form, the residual of `HeightConjecture` would be `StableHeightWith` alone. Those three leaves are not certified.

### H5. The graph (P16; **exact**)

The working rules give 41 vertices, 40 strongly connected components and 31 generators with W11-01, 32 without it; without R8 and R9 there are 41 components. Each of the 31 drop certificates was recomputed, eight of them losing more than one endpoint, and both one-premise controls of the joint rules fail as they should. The outer conjunct counts of all 41 statements and 31 literal Lean facts quoted by P16 match the archive. [Graph stage](../checks/fable_audit_w12_p04_p16_check.py#L1270-L1311), [text stage](../checks/fable_audit_w12_p04_p16_check.py#L1551-L1571)

**Novelty.** P16 reports no new whole-file implication, and that is confirmed. At clause level, sixteen of its leaves are Lean theorems (section 2.4), and the regulator clause, `Szpiro → Count`, `RankEq`, `FibreIdentities`, `PlaneGenus` and the abc implication at statement level were already derived in earlier audits. New in P16 are the Ackermann step of rank 3, the class-group generalization of rank 6 and the proof sketches of section 2.3. New in this audit are the Serre reduction H3 with targets 1 and 5 (no earlier report compares the Serre threshold with the large-image threshold), the assembly of rank 4, the supplement Q5 and the failure of $(f_2+2)/8$ at the prime $2$. The correction Q1 restores a Wave 5 result. In P04, three of the six cells are new (H1). A later response, W13-P02, extends the sweep at $3$ and still lists 24a1, 64a1 and 32a1 as open (*its rows* *(private archive)*); it is not audited here.

---

## 4. Refuted and qualified

**Q1. P16's refutation of the slope route is wrong (`REFUTED`).** *P16 section 4.7* *(private archive)* says that products of Legendre curves with $\lambda=2^k$ have stable height over conductor tending to $1/6$ per factor, and that [`SlopeSharp`](../../statements_only/statements_only/HeightConjecture.lean#L294-L297) stays open. The Wave 5 audit had already proved `SlopeSharp` with this very family ([line 188](../wave-05/fable_remaining_archive_deep_audit.md#L188-L188)), and the [wiki](../../wiki/pages/03-diophantine-engine.md) records it. For $E_k:y^2=x(x-1)(x-2^k)$ the verifier finds, exactly:

- $j=(\lambda^2-\lambda+1)^3/\bigl(2^{2k-8}(\lambda-1)^2\bigr)$ in lowest terms, so $h(j)=\log(\lambda^2-\lambda+1)^3$ lies between $(6k-1)\log2$ and $6k\log2$;
- $\log\lvert j\rvert$ lies between $(2k+7)\log2$ and $(2k+9)\log2$; the remaining part, about $4k\log2$, sits at the finite places;
- good reduction outside $2(2^k-1)$, so the sum of $\log p$ over bad primes is below $(k+1)\log2$.

The stable Faltings height is $h(j)/12$ up to $O(\log h(j))$. Hence the ratio is at least $(6k-1)/(12(k+1))$ up to that term: $0.4994$ at $k=1000$, with limit $1/2$ from below. P16's $1/6$ is the archimedean part $\log\lvert j\rvert/12$ alone: $0.1674$ at $k=1000$. The curve $E_k$ is the Frey curve of $1+(2^k-1)=2^k$. For a number field $K$, base change keeps the stable height and bounds the normalized sum over bad places by $(k+1)\log2$; the $g$-th power multiplies the height by $g$. So for every $a<g/2$ and every $C$ a large $k$ gives the inequality of `SlopeSharp`. The arithmetic is **exact**; the height comparison, additivity and base change are classical and **derived**. [Slope stage](../checks/fable_audit_w12_p04_p16_check.py#L1426-L1471)

**Q2. `SerreUniformity` does not remain whole (`QUALIFIED`).** *P16* *(private archive)* refutes the threshold comparison at $d=2$, correctly, and concludes that the clause remains in the core. It fails only at $d=2$ (H3).

**Q3. The regulator clause is not proved by P16's argument alone (`QUALIFIED`).** See section 2.2. [`Generates`](../../statements_only/statements_only/LangSilvermanConjecture.lean#L322-L323) means Zariski density of a saturation, which the argument handles. The gap is the unstated use of the Néron–Tate theorem for the archive's own `canon`. The Minkowski constant is right. The Wave 5 audit gives the same argument and names that input.

**Q4. Labels (`QUALIFIED`).** Sixteen leaves are already Lean theorems (section 2.4); P16 marks most of them `PROVED` or as identified targets. The degree-zero row of the abc comparison (*line 125* *(private archive)*) is arithmetically right and vacuous, since no number field has degree $0$.

**Q5. The 277 model (`VERIFIED`, with a supplement).** P16's enumeration over $\mathbb F_2$ and $\mathbb F_{277}$ points does not by itself exclude singular points over the algebraic closures. The audit adds the missing step: in characteristic $2$, $\partial_y$ forces $x=1$, where $\partial_x=1$; in characteristic $277$, $\gcd(D,D')=x-22$. The node $(22,101)$, the non-residue $153$ and the smoothing coefficient $228$ are confirmed.

**Q6. P04, three statements (`QUALIFIED`).**

1. *Line 71* *(private archive)*: "residual degree $1$". The value group is $\tfrac18\mathbb Z$ already on $\mathbb Q(x)$. The quadratic step has $e=1$ and a purely inseparable residue extension of degree $2$: $\kappa^2=\psi^4/s^{17}$ in the residue field. That is the wild phenomenon.
2. *Lines 117–122* *(private archive)*: the formulas for $w(h)$ and $w(\delta h/h)$ on $2\le w(\psi)\le9/4$ are equalities inside the interval and only bounds at both ends. At $2$ the value of $4-\psi$ is undetermined; at $9/4$ two terms tie. The case tree of H1 treats the ends separately, and the result $7/8$ stands. Outside the critical chart the single witness $y$ suffices; *P04's bound $3/4$ there* *(private archive)* is true and not sharp.
3. *Lines 286–298* *(private archive)*: the endpoint formula has terms at $2$ and $3$ only. It is right for curves whose additive primes lie in $\{2,3\}$. 49a1, one of the 18 inputs, has type III at $7$ with stable slope $1/4$, so its endpoint needs a term at $7$.

**Q7. Not replayed.** The six attachments of P04 and the two of P16; P04's claim that every good or multiplicative cell has $\lambda_p=0$ (**derived**, not in the verifier); the external reference of *P16 lines 803–810* *(private archive)* for projective `Special → Hyperbolic`.

---

## 5. Per-probe claim tables

### 5.1 W12-P04

| Claim | Lines | Verdict | Evidence |
|---|---|---|---|
| $\lambda_2(y^2=x^3-x)=7/8$, $k_2(m)=\lceil7m/8\rceil$ | *11–29* *(private archive)* | `VERIFIED` | exact, both directions (H1) |
| slopes $3/4$ and $1$ fail at $m=4$ and $m=8$ | *31–43* *(private archive)* | `VERIFIED` | exact; already Wave 11 K11 |
| obstruction valuation and rates $1,\ 7/8,\ 7/8$ | *49–95* *(private archive)* | `VERIFIED`; wording `QUALIFIED` | exact; Q6.1 |
| matching upper bound | *99–130* *(private archive)* | `VERIFIED`; formulas `QUALIFIED` | case tree with 10 leaves; Q6.2 |
| six-cell table | *136–143* *(private archive)* | `VERIFIED` | exact (H1) |
| good and multiplicative cells have slope $0$ | *145–149* *(private archive)* | accepted | derived (Q7) |
| $E_0$ normalization, shift $5$ | *151–158* *(private archive)* | `VERIFIED` | exact |
| 27a1 obstruction and bound $5/6$ | *160–189* *(private archive)* | `VERIFIED` | exact; tree with 9 leaves |
| 32a1 is $I_3^*$; 32a1 and 64a1 minimal | *193–210* *(private archive)* | `VERIFIED` | exact (H2) |
| discriminant–Swan law: one failure, five fits | *214–234* *(private archive)* | `VERIFIED` | exact (H2) |
| stable slopes $3/4,\ 1/2,\ 3/4$; 27a1 good model with $e=12$ and $v_w(\omega_{\mathrm{good}}/\omega)=9$ | *238–263* *(private archive)* | `VERIFIED` | exact |
| height normalization and endpoint formula | *265–298* *(private archive)* | `QUALIFIED` | Q6.3 |
| mass of $E_0$ | *300–305* *(private archive)* | `VERIFIED` | numeric, $4.861490514$ |
| five open cells, lower bounds and candidates | *309–329* *(private archive)* | `VERIFIED` as stated; cells stay open | exact table; lower bounds derived (H2) |

### 5.2 W12-P16

| Claim | Lines | Verdict | Evidence |
|---|---|---|---|
| 41 statements, 40 components, 31 generators; no new whole-file implication | *5–28* *(private archive)*, *36–79* *(private archive)* | `VERIFIED` | exact (H5) |
| ten reached endpoints | *83–100* *(private archive)* | `VERIFIED` | read |
| abc: fixed degree implies all degrees | *102–131* *(private archive)* | `VERIFIED`; existing for $d\ge1$ | exact; rank 2 |
| roster of 31 generators | *135–173* *(private archive)* | bookkeeping `VERIFIED`; rows 18 and 21 corrected | Q1, Q2; content as in the rows below |
| class groups: polynomial inequality, least coefficient $1$ | *179–264* *(private archive)* | `VERIFIED`; existing | exact |
| class groups with different constants | *266–296* *(private archive)* | accepted | derived; rank 6 |
| Faltings cosets: computability, domination, both Ackermann clauses | *326–346* *(private archive)* | `VERIFIED`; two parts existing | read; rank 3 |
| `AdditionLawsExist`; four Sharp Mordell leaves; five BMY structural clauses | *304–324* *(private archive)*, *353–474* *(private archive)*, *506–559* *(private archive)* | not certified | section 2.3 |
| BMY: the 277 model | *561–625* *(private archive)* | `VERIFIED` with supplement | exact; Q5 |
| BMY: four bounds to two | *627–677* *(private archive)* | `VERIFIED`; existing | exact |
| `LogFormsAreDivisorial` | *681–746* *(private archive)* | existing Lean theorem | read |
| Bombieri–Lang reductions | *750–810* *(private archive)* | not certified; `SizedDataExist` existing | Q7 |
| height package: three leaves | *818–865* *(private archive)* | not certified | section 2.3 |
| height package: slope route refuted | *867–877* *(private archive)* | **`REFUTED`** | Q1 |
| Lang–Silverman: first clause; regulator clause | *881–947* *(private archive)* | existing; `QUALIFIED` | Q3 |
| Serre: large image implies strong uniformity | *955–978* *(private archive)* | existing Lean theorem | exact thresholds |
| Serre: `SerreUniformity` remains | *980–1003* *(private archive)* | near miss `VERIFIED`; conclusion `QUALIFIED` | Q2 |
| Shafarevich: `Szpiro` implies `Count` | *1007–1036* *(private archive)* | accepted | derived; section 2.2 |
| torsion package | *1040–1071* *(private archive)* | existing Lean theorems | read |
| savings ledger and drop certificates | *1189–1319* *(private archive)* | `VERIFIED` as bookkeeping | exact (H5) |

---

## 6. Verifier execution and receipts

```
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w12_p04_p16_check.py
PASS: fable_audit_w12_p04_p16_check.py | stage=all | ground=python | sha256=8be661fa2a158ac3 | results=5df2c48cd0dad230 | runtime=0.23s | maxRSS=73.5MB
```

| Stage | Time | Covers |
|---|---:|---|
| `custody` | `0.007 s` | sizes, digests and 51 anchors of the two responses; prompt digests; 41 archive files; uncollected attachment links (6 and 2) |
| `tate` | `0.033 s` | Tate's algorithm on 18 models at every bad prime; conductors; minimality of 32a1 and 64a1 |
| `lower` | `0.096 s` | six divisorial valuations, the invariant derivation, the two rates; P04's printed values |
| `upper` | `0.020 s` | six case trees with 43 leaves; thresholds for $m\le8$; first separating $m$ |
| `laws` | `0.036 s` | three slope laws on eleven cells; good model of 27a1; mass of $E_0$; the prime $7$ of 49a1 |
| `graph` | `0.001 s` | closures, components, generator counts, 31 drop certificates, two controls |
| `numerics` | `0.026 s` | abc exponents, class-group polynomial, Serre thresholds, the 277 model, Shafarevich bookkeeping, Minkowski constant |
| `slope` | `0.001 s` | the family $y^2=x(x-1)(x-2^k)$ for 40 values of $k$ |
| `text` | `0.004 s` | outer conjunctions of the 41 statements and 31 quoted facts |
| **total** | **`0.23 s`** | max RSS `73.5 MB`, result digest `5df2c48cd0dad230307aa80b7687ed7d8234337cac81dc407c97a203a650a803` |

`--selftest` (`0.46 s` wall) prints `CHECKPOINT_RESUME_ROUNDTRIP_OK` and `MUTATION_CONTROLS_OK 10/10`. In a `tempfile.TemporaryDirectory()` it computes one stage, resumes it inside a full run, resumes every stage, and rejects a checkpoint whose script digest differs. Each stage and each mutation runs under `signal.alarm(15)`. The ten mutations: a changed Tate coefficient; a changed key value and a changed derivation in a lower bound; a lowered upper bound, a wrong witness and a deleted case in a tree; a law declared universal; a deleted graph edge; the Serre constant $262144$ for $252500$; and the archimedean reading of the slope. The verifier was complete at hand-off and was not modified in this session.

---

## 7. Limits

1. **No Lean build.** Section 2 compares signatures. It does not rebuild any module, and the ranked targets are proposals with proofs on paper.
2. **Derived, not machine-checked.** The passage from the two rates to every function in the lower bounds of H1; the height comparison behind Q1; the restriction argument for stable lower bounds; the Néron–Tate and Minkowski inputs of the regulator clause; the count of elements of bounded height; slope $0$ on good and multiplicative cells.
3. **Not certified.** The geometric leaves of section 2.3 and the two reductions in the last row of section 2.2. They may all be correct. This audit does not vouch for them.
4. **Open.** The five dyadic cells 24a1, 32a1, 64a1, 128a1 and 256a1, and `SerreUniformity` for quadratic fields.
5. **Not collected.** Both certificate bundles (Q7).
