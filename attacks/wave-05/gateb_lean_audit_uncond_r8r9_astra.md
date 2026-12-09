# Gate-B Lean audit 8 — unconditional conjuncts and the R8/R9 bridges

**All seven exported theorems pass kernel replay, axiom checks and exact archive type checks at `4864babc74be5a86390383b6199a7c5075f0daff`. Hold blanket four-layer sign-off for the bundle.** Its R9 proof introduces the private predicate `umcGood`. The file proves that its actual numerical base satisfies the predicate. It lacks the required same-file counterexample when a key hypothesis is dropped. The other five exports have no dependency on this predicate. [Predicate and base witness](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L368-L369) · [Proof of the witness](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L433-L442) · [Same-file rule](../../tools/spec_integrity_checklist.md#L10-L16)

The two R8 exports identify the plane height bound in both directions and retain `PlaneGenus` in the full decomposition. The two R9 exports compare numerical bounds and apply that comparison to **one** eligible affine point set. The full reverse R8 still requires the genus comparison. Full R9 requires the geometric passage from a smooth proper curve to counted affine points and control of their total. The full implications appear separately in the W5-08 lock and carry prose-derived evidence in wiki B76 and B77. [Full target types](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L362-L376) · [Wiki B76 and B77](../../wiki/pages/10-verified-building-blocks.md#L517-L523) · [Previously verified plane component](../../wiki/pages/10-verified-building-blocks.md#L623-L625)

## Source custody and compiler results

The target had **491 lines and 24,408 bytes**. Its SHA-256 was `87210e0641d1cb99639009303d873b09afaa3c7121423c6bde621d21773e4a3e` before compilation and after the mathematical probes. The Git blob at the pin, the working file and the source actually compiled agreed byte for byte. The shared checkout started at the pin and had advanced to `d6515e0fca1bae09a78c6b813276fea256a7745c` at the post-probe check. All seven audited files, the checklist, toolkit and wiki protocol tools still matched the original pin. [Target imports](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L1-L11) · *Toolkit compilation* *(private archive)*

I read the six named members of the original local `statements_only.tar` (SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`). Each member matched its pinned Git blob, working source, toolkit build copy and source-hash stamp. All six were compiled in a fresh scratch directory. Their objects also matched the separately supplied cached objects byte for byte.

| Archive module | Source SHA-256 | Fresh object SHA-256 | Stored kernel declarations |
|---|---|---|---:|
| [EffectiveFaltingsCosets](../../statements_only/statements_only/EffectiveFaltingsCosets.lean) | `51fd4eed0ad55569f90d76bbef394f6541ec0a6194cb39dc4c743f999685a3cb` | `774731f1c3bc65db2de0930f0da8693e692e94117ed7d8d0d7de0ba614c27eaf` | 155 |
| [SzpiroConjecture](../../statements_only/statements_only/SzpiroConjecture.lean) | `5b263260bd27c4c5df723b5ad31f7bdfaf741e150e8454b59d168a8b76e0c77d` | `d5e127c9aa63b066d2cb09224140de65595de46780756b1df8844833a525ecef` | 89 |
| [MordellPlaneCurves](../../statements_only/statements_only/MordellPlaneCurves.lean) | `c13055d5ae5ec9e3734edc6b80d12c4aab876976b381642a136bb65ffc3b9b47` | `5980036346ca781c50774f24f5eb816b113aad3b4460b671cbce102014e90c1a` | 10 |
| [EffectiveMordell](../../statements_only/statements_only/EffectiveMordell.lean) | `ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a` | `3fd567810eb1710abc31ec9734dff6057939ab7f708830de21a40ab4c26c4d22` | 48 |
| [UniformBombieriLang](../../statements_only/statements_only/UniformBombieriLang.lean) | `67d4daeeba9253703487c9841615dcdecb04a47f4baf911fb9728593e371ede4` | `50fe0c3fdef205d1925d0fbb223b64adf87d12d274beba6534efc3a6b73638ba` | 16 |
| [UniformMordellCount](../../statements_only/statements_only/UniformMordellCount.lean) | `9bc7b753e1190f9dcc3cfccf39de4b6b8d20393c76bd3db34edeb5b2646d1166` | `48bace15017da0382b30bbc130960ca307c1f44c89135f6d4d882aff9d54b338` | 40 |

| Check | Observed result |
|---|---|
| Toolchain | Lean `4.34.1`, release `5045d0056413266e57c625dcd7c365b10e377c52`. Mathlib source HEAD, dependency lock and provisioned manifest all identify `d13f23b723b8a846827a245b89c10fc7d3f11612`. The prebuilt root `Mathlib.olean` SHA-256 is `14aeb8d4c69f45d6d9a29adf04bb5fa23de9a50e1ca7afe3e26316abc69146fe`. |
| Unchanged toolkit compile | Exit **0**, 0 errors, 0 warnings, 4.289 s. Only the fresh target and archive object roots and the toolkit’s eight pinned package roots were on the candidate’s `LEAN_PATH`. |
| Toolkit `#print axioms` | Exit **0**, 7/7 exports, 0 nonstandard axioms, 3.810 s. The toolkit assigns its automatic `[lean-direct]` tag from these mechanical checks. The checklist also requires the specification review. |
| `leanchecker -v` | Exit **0**. Stdout was `replaying DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges`, stderr was empty. The replayed candidate object SHA-256 is `adeeacbdaeae19a7a933de0fb888dfa6ea44fe7533c701862bba2dd3522317fe`. Replay scope was the candidate, against rebuilt archive modules and prebuilt Lean/Mathlib dependencies. |
| Independent interfaces | Both scratch compiles exited **0**. All 7/7 theorem constants passed direct assignment and definitional type comparison. All seven deliberately different interfaces were distinguished. |
| Mathematical probes | `Adversarial.lean` and `ChartProbe.lean` each exited **0** with empty diagnostics. Their checks and full sources appear below. |

## Exact statements and mathematical soundness

`ArchiveTypes.lean` imported just the six archive modules, with the candidate absent from its search path. It specified the target propositions using the archive definitions and, where useful, their expansions. A second file imported that object and the candidate. It made seven assignments of the form `example : Expected := @theoremName`, compared each actual kernel type to the independently compiled expected body with `Lean.Meta.isDefEq`, and compared binder visibility for the outer telescope and its direct premises. All seven declarations have zero universe parameters. Their written outer telescope lengths, before unfolding named propositions, are **1, 0, 1, 0, 0, 3, 17** in the order below. No hidden premise or typeclass argument was needed.

| Export | Exact archive content and proof |
|---|---|
| `effectiveFaltingsCosets_jump_computable` | For **every fixed** natural `j`, the `j`-fold jump of the specific `vojtaConst` is computable. The proof builds the diagonal comparison constant, the auxiliary constants, the block size and the bounded sum for the base by primitive recursion. For primitive-recursive `G`, both the 99-step iteration count and iteration of `G` by that count are primitive recursive. Seven jumps give `vojtaConst`, then induction supplies every fixed `j`. This is the first conjunct of `ExplicitWith`. The export makes no joint primitive-recursion assertion in `(j,b)`. [Export and construction](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L252-L282) · [Jump closure](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L76-L93) · [Archive seed](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L359-L385) · [Archive conjunct](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L412-L418) |
| `szpiroConjecture_constantComputable` | The kernel type expands to binary computability of `7 * tower (100*(d+1)) (d+(36*m+40)) + 72`. Tower recursion iterates `y ↦ 2^y` starting at the supplied input. Composition gives the exact archived constant. The discriminant/conductor inequalities are the separate `OverField` and `OverRationals` obligations. [Export and construction](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L286-L326) · [Tower and sharp constant](../../statements_only/statements_only/SzpiroConjecture.lean#L11-L24) · [Field substitution](../../statements_only/statements_only/SzpiroConjecture.lean#L79-L87) · [Archive conjunction](../../statements_only/statements_only/SzpiroConjecture.lean#L175-L191) |
| `effectiveFaltingsCosets_cutOutInWeight_implies_offCosets` | From the archived `CutOutInWeight`, with exponent `(g+2)^(2*(g+2)^2)`, this proves the first conjunct of `AckermannBounds` at the two exact row-17 bounds. The coset branch retains the **same** infinite subgroup and the containment for every translated point. It forgets exactly the bounded cut-out certificates for the subgroup and its translate. The height branch passes through unchanged, including coefficient heights, field degree and discriminant. The stronger cut-out assertion is an explicit premise. [Export](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L330-L338) · [Weak conclusion](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L299-L309) · [Strong source](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L392-L408) · [Weights and conjunction](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L420-L429) |
| `mordellPlaneCurves_iff_effectiveMordell_plane` | `MordellPlaneCurves.Statement ↔ EffectiveMordell.Arithmetic.CurveHeights.Plane`. The field degree is substituted using the archived equality. The proof rewrites a point of `Fin 2 → K` as its two coordinates and takes both components of the maximum bound. The reverse direction chooses the actual field degree and the vector `![x,y]`, and combines the two coordinate bounds. Irreducibility, the large-height predicate, degree, coefficient heights, point equation, and both explicit powers are preserved. [Export](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L342-L359) · [Maximum form](../../statements_only/statements_only/MordellPlaneCurves.lean#L45-L68) · [Coordinate form](../../statements_only/statements_only/EffectiveMordell.lean#L35-L52) |
| `effectiveMordell_iff_mordellPlaneCurves_and_planeGenus` | `EffectiveMordell.Statement ↔ (MordellPlaneCurves.Statement ∧ EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus)`. The proof replaces only the left conjunct of the archived conjunction with the preceding equivalence. The right conjunct still asks for the smooth-curve presentation with differential genus at least two. [Export](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L361-L364) · [Archive genus and conjunction](../../statements_only/statements_only/EffectiveMordell.lean#L98-L107) |
| `uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound` | For all naturals `b, σ` with `σ ≤ ack 20 (b+5)`, one has `ack 23 (σ+1) ≤ degreeBound b`. Put `F(b)=ack (4*b+21) (b+5)`. Strict increase from row 20 to 21 gives `σ+1 ≤ F(b)`. Since `F(b) ≥ 1`, monotonicity in both arguments gives `ack 23 (σ+1) ≤ F(F(b))`. A monotone function growing by at least two has `G^[99] b ≥ 2`, so `G(G(b)) ≤ jump G b`. The proof propagates monotonicity and growth through the remaining fifteen jumps. The archive uses exactly sixteen. [Growth lemmas](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L368-L431) · [Export](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L433-L467) · [Archive bound](../../statements_only/statements_only/UniformMordellCount.lean#L9-L19) |
| `uniformBombieriLang_count_le_uniformMordellCount_degreeBound` | Assumes the full uppercase `UniformBombieriLang.Statement` and uses its `Count` projection. The checked telescope retains the algebraically closed characteristic-zero field, `N ≤ σ`, the size cap, algebraic independence of `t`, the rank bound on the intermediate field, the exact weight cut-out, and the general-type premise for **every** extension field and point satisfying the polynomial implication. The set counted is exactly the archive’s `points (K : Set k) X`. The proof casts the numerical inequality into `ENat` and applies transitivity. The target curve statement instead quantifies over a smooth proper geometrically integral curve and counts sections at `genus + finrank ℚ F`. [Export](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L469-L491) · [Count and its outer hypotheses](../../statements_only/statements_only/UniformBombieriLang.lean#L82-L100) · [Point set](../../statements_only/statements_only/UniformBombieriLang.lean#L64-L75) · [Curve sections](../../statements_only/statements_only/UniformMordellCount.lean#L56-L71) |

## Vacuity and scope tests

- **Fixed functions and the coset projection.** Scratch proofs established positivity of the actual `vojtaConst` at every input and obtained its computability at `j=0`. The field sharp constant is at least 72. Removing its discharged conjunct gives exactly `SzpiroConjecture.Statement ↔ OverField ∧ OverRationals`. In the cosets archive the projection removes the redundant weak off-coset conjunct even in the full statement, leaving `ExplicitWith vojtaConst ∧ (row-18 CosetListWith) ∧ CutOutInWeight`. A propositional witness in the probe shows how forgetting witness properties can lose information. It makes no claim of a geometric counterexample to the converse. [Cosets statement](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L412-L429) · [Sharp constant](../../statements_only/statements_only/SzpiroConjecture.lean#L79-L87)
- **R8.** The two archived absolute heights, valuation-based genus predicates, and `HasLargeHeight` predicates were pairwise definitionally equal on common inputs (`rfl`). The zero polynomial fails the large-height premise by irreducibility. The pair `(0,1)` refutes recovering a maximum bound from the first coordinate alone. Lean proved the residual equivalence `(MordellPlaneCurves.Statement → EffectiveMordell.Statement) ↔ (MordellPlaneCurves.Statement → PlaneGenus)`. [Plane hypothesis](../../statements_only/statements_only/MordellPlaneCurves.lean#L38-L47) · [Smooth genus comparison](../../statements_only/statements_only/EffectiveMordell.lean#L89-L107)
- **R9 helper.** The probe used the actual private kernel constant. The function `x ↦ x+2` satisfies both conditions. Identity is monotone, but fails two-step growth at zero and falsifies `2 ≤ id^[99] 0`. Conversely, the function `D(0)=4`, `D(x)=x+2` for positive `x`, satisfies the growth bound everywhere and fails monotonicity at `0,1`. Lean computed `jump D 0 = 402` and `jump D 1 = 399`. The jump can therefore lose monotonicity when its input lacks that hypothesis. Both controls are external to the frozen file. The source’s positive theorem is named `umcGood_base`. Neither prescribed companion name occurs, and the negative companion is absent even in substance. The helper occurs in the proof dependencies of exactly the two R9 exports and in none of the seven public types. [Predicate and preservation](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L368-L423) · [Source witness](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L433-L442) · [Witness rule](../../tools/spec_integrity_checklist.md#L13-L15)
- **R9 size cap.** Equality at `σ = ack 20 (b+5)` works for every `b`. Dropping every upper bound on `σ` fails for **each** fixed `b`. Choose `σ = degreeBound b` and use `σ < σ+1 < ack 23 (σ+1)`. This establishes the need for some restriction and leaves sharpness of row 20 open. [Bound and proof](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L444-L467)
- **R9 affine geometry.** At `b=0, σ=N=1`, take `k=AlgebraicClosure ℚ`, `t=∅`, the bottom intermediate field over `adjoin ℚ t`, and the singleton origin on the affine line. The coordinate polynomial cuts it out in weight one. Any extension-field point satisfying the vanishing implication has coordinate zero. Its generated field has the archive’s dimension-zero general-type witness (empty basis, weight one, coefficient one, empty determinant one). The extension rank is one and the set of rational coordinate points has `encard=1`. Lean applied export seven to these data under precisely its stated global premise. At the **same** field and parameters the entire affine line is also cut out in weight one but has infinitely many rational coordinate points, by an explicit injection from the bottom field. Thus the other local hypotheses alone permit an infinite chart. Neither example identifies an affine chart of a genus-at-least-two curve. For full R9 the remaining geometric work includes construction of admissible charts, verification of their general-type condition, comparison of section points, and a bound for the chart total. [Archive general type](../../statements_only/statements_only/UniformBombieriLang.lean#L41-L48) · [Cut-out and point set](../../statements_only/statements_only/UniformBombieriLang.lean#L64-L75) · [Full R9 target](../../statements_only/statements_only/UniformMordellCount.lean#L58-L71)

## Imported-environment axiom census

The audit enumerated `env.header.moduleData[idx].constNames` for each compiled module, checked equality with `constants.map (·.name)`, verified each owner and required a lookup in the kernel environment. It ran `Lean.collectAxioms` on **70 target declarations and 358 archive declarations**. Every one of the 70 was safe, total and within the standard axiom set. Walking the stored type-and-value dependencies inside these seven modules from each target declaration also reached zero archive placeholders.

The target has **49 source declarations** (7 public theorems, 34 private theorems and 8 private definitions) and **21 generated declarations**. Of the 70 stored names, 58 are private and 12 are non-private. Five of the latter are generated `_proof_1_*` theorems under the public numerical comparison. The seven additional `_boxed` names in the IR table have no kernel declaration. Every exported theorem used exactly `propext`, `Classical.choice` and `Quot.sound`.

| Transitive axioms | Target declarations |
|---|---:|
| None | 6 |
| `propext` | 6 |
| `propext`, `Quot.sound` | 23 |
| `propext`, `Classical.choice`, `Quot.sound` | 35 |
| Contains `sorryAx` or another nonstandard axiom | 0 |

Each archive control had the expected uppercase statement type. All six yielded **the three standard axioms plus `sorryAx`**. They were the only archive declarations outside the allowlist. The separate `#print axioms` run, using exact kernel names including generated and private names, agreed entry by entry for all **76** target declarations and controls. Its transcript SHA-256 is `f5b750b725736bfc693d142775c67790194163d45e4c7730bb26801ca0e5042a`. [EffectiveFaltingsCosets control](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L431) · [SzpiroConjecture control](../../statements_only/statements_only/SzpiroConjecture.lean#L193) · [MordellPlaneCurves control](../../statements_only/statements_only/MordellPlaneCurves.lean#L70) · [EffectiveMordell control](../../statements_only/statements_only/EffectiveMordell.lean#L121) · [UniformBombieriLang control](../../statements_only/statements_only/UniformBombieriLang.lean#L102) · [UniformMordellCount control](../../statements_only/statements_only/UniformMordellCount.lean#L73)

<details>
<summary>All 70 target declarations with source lines and axiom sets</summary>

`P` is `propext`, `C` is `Classical.choice`, and `Q` is `Quot.sound`. Private rows omit their common kernel prefix `_private.DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.0.`. Generated rows link to the enclosing source declaration.

| Declaration | Kernel kind | Name visibility | Axioms | Source |
|---|---|---|---|---|
| `primrec_natPow` | theorem | private | P C Q | [L35](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L35) |
| `primrec_add` | theorem | private | P C Q | [L49](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L49) |
| `primrec_mul` | theorem | private | P C Q | [L53](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L53) |
| `primrec_pow` | theorem | private | P C Q | [L57](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L57) |
| `primrec_sum_range` | theorem | private | P C Q | [L61](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L61) |
| `primrec_efcJump` | theorem | private | P C Q | [L78](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L78) |
| `primrec_efcJump_iterate` | theorem | private | P C Q | [L87](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L87) |
| `primrec_efcJump_iterate._f` | def | private / generated | P C Q | [L87](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L87) |
| `primrec_efcJump_iterate.match_1_1` | def | private / generated | ∅ | [L87](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L87) |
| `primrec_constantSizeC` | theorem | private | P C Q | [L95](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L95) |
| `efcDiagB` | def | private | P | [L103](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L103) |
| `efcDiagE` | def | private | P | [L105](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L105) |
| `efcDiagAb` | def | private | P | [L109](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L109) |
| `efcDiagH` | def | private | P | [L112](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L112) |
| `efcDiagY` | def | private | P | [L115](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L115) |
| `efcDiagOut` | def | private | P | [L118](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L118) |
| `primrec_efcDiagB` | theorem | private | P C Q | [L121](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L121) |
| `primrec_efcDiagE` | theorem | private | P C Q | [L124](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L124) |
| `primrec_efcDiagAb` | theorem | private | P C Q | [L145](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L145) |
| `primrec_efcDiagH` | theorem | private | P C Q | [L155](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L155) |
| `primrec_efcDiagY` | theorem | private | P C Q | [L164](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L164) |
| `primrec_comparisonConstantDiagonal` | theorem | private | P C Q | [L174](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L174) |
| `primrec_auxiliaryConstant` | theorem | private | P C Q | [L190](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L190) |
| `primrec_constantM` | theorem | private | P C Q | [L200](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L200) |
| `primrec_constantC` | theorem | private | P C Q | [L208](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L208) |
| `primrec_constantH` | theorem | private | P C Q | [L215](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L215) |
| `primrec_constantZero` | theorem | private | P C Q | [L225](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L225) |
| `primrec_blockSize` | theorem | private | P C Q | [L231](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L231) |
| `primrec_vojtaBaseBound` | theorem | private | P C Q | [L252](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L252) |
| `primrec_vojtaConst` | theorem | private | P C Q | [L274](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L274) |
| `effectiveFaltingsCosets_jump_computable` | theorem | non-private | P C Q | [L278](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L278) |
| `primrec₂_szpiroTower` | theorem | private | P C Q | [L286](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L286) |
| `primrec₂_szpiroSharpConstant` | theorem | private | P C Q | [L299](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L299) |
| `primrec₂_szpiroSharpConstant.match_1_1` | def | private / generated | ∅ | [L299](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L299) |
| `primrec₂_szpiroFieldSharpConst` | theorem | private | P C Q | [L307](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L307) |
| `primrec₂_szpiroFieldSharpConst.match_1_1` | def | private / generated | ∅ | [L307](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L307) |
| `szpiroConjecture_constantComputable` | theorem | non-private | P C Q | [L324](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L324) |
| `effectiveFaltingsCosets_cutOutInWeight_implies_offCosets` | theorem | non-private | P C Q | [L330](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L330) |
| `fin2_vec_eta` | theorem | private | P C Q | [L342](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L342) |
| `mordellPlaneCurves_iff_effectiveMordell_plane` | theorem | non-private | P C Q | [L346](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L346) |
| `effectiveMordell_iff_mordellPlaneCurves_and_planeGenus` | theorem | non-private | P C Q | [L361](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L361) |
| `umcGood` | def | private | ∅ | [L368](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L368) |
| `umc_self_le_iterate` | theorem | private | P Q | [L371](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L371) |
| `umc_self_le_iterate._f` | def | private / generated | P Q | [L371](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L371) |
| `umc_self_le_iterate.match_1_1` | def | private / generated | ∅ | [L371](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L371) |
| `umc_iterate_mono_steps` | theorem | private | P Q | [L378](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L378) |
| `umc_two_le_iter99` | theorem | private | P Q | [L385](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L385) |
| `umc_two_le_iter99._proof_1_1` | theorem | private / generated | P Q | [L385](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L385) |
| `umc_two_le_iter99._proof_1_2` | theorem | private / generated | P Q | [L385](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L385) |
| `umc_comp_self_le_jump` | theorem | private | P Q | [L396](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L396) |
| `umc_comp_self_le_jump._proof_1_1` | theorem | private / generated | P Q | [L396](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L396) |
| `umc_le_jump` | theorem | private | P Q | [L404](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L404) |
| `umc_le_jump._proof_1_1` | theorem | private / generated | P Q | [L404](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L404) |
| `umcGood_jump` | theorem | private | P Q | [L411](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L411) |
| `umcGood_jump._proof_1_1` | theorem | private / generated | P Q | [L411](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L411) |
| `umc_le_jump_iterate` | theorem | private | P Q | [L425](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L425) |
| `umc_le_jump_iterate._f` | def | private / generated | P Q | [L425](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L425) |
| `umc_le_jump_iterate.match_1_1` | def | private / generated | ∅ | [L425](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L425) |
| `umcBase` | def | private | P Q | [L433](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L433) |
| `umcGood_base` | theorem | private | P C Q | [L435](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L435) |
| `umcGood_base._proof_1_1` | theorem | private / generated | P Q | [L435](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L435) |
| `umcGood_base._proof_1_2` | theorem | private / generated | P Q | [L435](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L435) |
| `umcGood_base._proof_1_3` | theorem | private / generated | P Q | [L435](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L435) |
| `uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound` | theorem | non-private | P C Q | [L444](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L444) |
| `uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound._proof_1_1` | theorem | non-private / generated | P Q | [L444](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L444) |
| `uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound._proof_1_2` | theorem | non-private / generated | P Q | [L444](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L444) |
| `uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound._proof_1_3` | theorem | non-private / generated | P Q | [L444](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L444) |
| `uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound._proof_1_4` | theorem | non-private / generated | P Q | [L444](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L444) |
| `uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound._proof_1_5` | theorem | non-private / generated | P Q | [L444](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L444) |
| `uniformBombieriLang_count_le_uniformMordellCount_degreeBound` | theorem | non-private | P C Q | [L469](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L469) |

</details>

## Wiki submission and validation

`python3 wiki/tools/submit_inbox.py` accepted exactly one verification entry, `20261210-043731_gate-b-audit-8_unconditional-r8-r9_5ebb.md` (SHA-256 `aa6327868ef02c2e189956a32cef5c37afcf7c908ad7da1418af95e3c667e959`). It uses repository-relative sources and the evidence level `computed` for this audit. The entry contains no personal or account names, email addresses, or machine paths.

`uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math` exited **0** after submission. Nine attack checks, the arithmetic framework and the B13 SymPy certificate passed. The validator reported 19 pages, 41 Lean inventory rows, zero broken internal links, 50 valid ledger/archive pairs, eight pending entries, and an absent curator lock.

## Reproduction

The original probes and transcripts are in `/tmp/gateb-audit8-4864bab.7faIL5lm`. The six complete probe sources are embedded below so the checks can be repeated after temporary storage expires. From the repository root, the following commands extract only those probe files under a fresh `/tmp/` directory. They compile the archive-only expectations without adding the target object to the search path, then replay the target and run the checks.

```sh
set -eu
audit_dir=$(mktemp -d /tmp/gateb-audit8-replay.XXXXXXXX)
export TMPDIR="$audit_dir" LEAN4341_WORK_DIR="$audit_dir/work" PYTHONDONTWRITEBYTECODE=1
mod=DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges
report=attacks/wave-05/gateb_lean_audit_uncond_r8r9_astra.md
lean_bin=$(python3 -B -c 'import runpy; print(runpy.run_path("tools/lean_4341_toolkit.py")["DEFAULT_LEAN_BIN"])')
export PATH="$(dirname "$lean_bin"):$PATH"
python3 -B - "$report" "$audit_dir" <<'PY'
from pathlib import Path
import re, sys
report, dest = map(Path, sys.argv[1:])
pattern = r"<summary><code>(\w+\.lean)</code></summary>\n\n```lean\n(.*?)\n```"
probes = re.findall(pattern, report.read_text(), re.S)
assert len(probes) == 6
for name, code in probes:
    (dest / name).write_text(code + "\n")
PY
python3 tools/lean_4341_toolkit.py compile "attacks/lean_direct/$mod.lean" --out-dir "$audit_dir/build" --timeout 240
export LEAN_PATH="$audit_dir/work/lib:$audit_dir/work/pinned-deps"
"$lean_bin" -j2 --root="$audit_dir" -o "$audit_dir/ArchiveTypes.olean" "$audit_dir/ArchiveTypes.lean"
export LEAN_PATH="$audit_dir/build/lib:$LEAN_PATH"
leanchecker -v "$mod"
export LEAN_PATH="$audit_dir:$LEAN_PATH"
for probe in Inventory AllPrint Interfaces Adversarial ChartProbe
do
  "$lean_bin" -j2 --root="$audit_dir" "$audit_dir/$probe.lean"
done
```

<details>
<summary><code>ArchiveTypes.lean</code></summary>

```lean
import EffectiveFaltingsCosets
import SzpiroConjecture
import MordellPlaneCurves
import EffectiveMordell
import UniformBombieriLang
import UniformMordellCount

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArchiveTypes
open EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm in
def JumpComputable : Prop :=
  ∀ j : ℕ, Computable (jump^[j] (jump^[7] (baseBound
    EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
    EffectiveFaltingsCosets.Arithmetic.blockSize)))

def SharpComputable : Prop :=
  Computable₂ fun d m : ℕ =>
    7 * SzpiroConjecture.AbcStatement.tower (100 * (d + 1)) (d + (36 * m + 40)) + 72

open EffectiveFaltingsCosets.AbelianSetting in
def CutProjection : Prop :=
  OffCutCosetsWith (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))
      (fun g => (g + 2) ^ (2 * (g + 2) ^ 2)) →
    OffCosetsWith (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))

def PlaneHeightIff : Prop :=
  MordellPlaneCurves.ExplicitBounds.CurveHeights.mordell_height_max_le ↔
    EffectiveMordell.Arithmetic.CurveHeights.Plane

open EffectiveMordell.Arithmetic in
def FullDecomposition : Prop :=
  (CurveHeights.Plane ∧ SmoothCurve.PlaneGenus) ↔
    (MordellPlaneCurves.ExplicitBounds.CurveHeights.mordell_height_max_le ∧ SmoothCurve.PlaneGenus)

open UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm in
def Domination : Prop :=
  ∀ b s : ℕ, s ≤ ack 20 (b + 5) →
    ack 23 (s + 1) ≤ (jump^[16] (fun n : ℕ => ack (4 * n + 21) (n + 5))) b

open UniformBombieriLang UniformPoints.PointBounds UniformBounds.GeneralPosition IntermediateField in
def CountTransfer : Prop :=
  (Uniform ∧ Lang ∧ Count) →
  ∀ (b : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (s N : ℕ),
    N ≤ s → s ≤ ack 20 (b + 5) →
    ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ s →
    ∀ X : Set (Fin N → k), CutOutInWeight s X →
      (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
        (∀ p : MvPolynomial (Fin N) k, (∀ x ∈ X, MvPolynomial.eval x p = 0) →
          MvPolynomial.aeval ξ p = 0) → BirationalTypes.GeneralType k (adjoin k (Set.range ξ))) →
      ({x ∈ X | ∀ i, x i ∈ (K : Set k)} : Set (Fin N → k)).encard ≤
        (UniformMordellCount.Arithmetic.CurveBounds.degreeBound b : ENat)

-- Each archive projection below has an explicit hypothesis of the uppercase proposition.
example (h : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst) :
    JumpComputable := h.1
example (h : SzpiroConjecture.Statement) : SharpComputable := h.2.1
example : SharpComputable = SzpiroConjecture.ConstantComputable := rfl
example (h : EffectiveFaltingsCosets.AckermannBounds) :
    EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith
      (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5)) := h.1
example (h : UniformBombieriLang.Statement) : UniformBombieriLang.UniformPoints.PointBounds.Count := h.2.2

end ArchiveTypes
```

</details>

<details>
<summary><code>Interfaces.lean</code></summary>

```lean
import ArchiveTypes
import DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
open ArchiveTypes

example : JumpComputable := @effectiveFaltingsCosets_jump_computable
example : SharpComputable := @szpiroConjecture_constantComputable
example : CutProjection := @effectiveFaltingsCosets_cutOutInWeight_implies_offCosets
example : PlaneHeightIff := @mordellPlaneCurves_iff_effectiveMordell_plane
example : FullDecomposition := @effectiveMordell_iff_mordellPlaneCurves_and_planeGenus
example : Domination := @uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound
example : CountTransfer := @uniformBombieriLang_count_le_uniformMordellCount_degreeBound

open Lean in
private def binderKinds : Expr → List BinderInfo
  | .forallE _ _ body bi => bi :: binderKinds body
  | .mdata _ e => binderKinds e
  | _ => []

open Lean in
private def telescopeWithDomains : Expr → List (BinderInfo × List BinderInfo)
  | .forallE _ dom body bi => (bi, binderKinds dom) :: telescopeWithDomains body
  | .mdata _ e => telescopeWithDomains e
  | _ => []

open Lean Meta in
run_meta do
  let pairs : List (Name × Name) := [
    (`effectiveFaltingsCosets_jump_computable, `ArchiveTypes.JumpComputable),
    (`szpiroConjecture_constantComputable, `ArchiveTypes.SharpComputable),
    (`effectiveFaltingsCosets_cutOutInWeight_implies_offCosets, `ArchiveTypes.CutProjection),
    (`mordellPlaneCurves_iff_effectiveMordell_plane, `ArchiveTypes.PlaneHeightIff),
    (`effectiveMordell_iff_mordellPlaneCurves_and_planeGenus, `ArchiveTypes.FullDecomposition),
    (`uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound, `ArchiveTypes.Domination),
    (`uniformBombieriLang_count_le_uniformMordellCount_degreeBound, `ArchiveTypes.CountTransfer)]
  for (actual, expected) in pairs do
    let ci ← getConstInfo actual
    let ei ← getConstInfo expected
    let some t := ei.value? | throwError "expectation has no body {expected}"
    unless ci.levelParams.isEmpty && ei.levelParams.isEmpty do throwError "extra universe parameter"
    unless ← withTransparency .all (isDefEq ci.type t) do throwError "type mismatch {actual}"
    unless telescopeWithDomains ci.type == telescopeWithDomains t do
      throwError "telescope binder visibility mismatch {actual}"
    IO.println s!"EXACT|{actual}|{expected}|{(binderKinds ci.type).length}"

def StrongerR8 : Prop := MordellPlaneCurves.Statement → EffectiveMordell.Statement
def StrongerR9 : Prop := UniformBombieriLang.Statement → UniformMordellCount.Statement
def ExtraPremise : Prop := True → Domination
def MissingWindow : Prop := ∀ b s : ℕ, ack 23 (s + 1) ≤ UniformMordellCount.Arithmetic.CurveBounds.degreeBound b

open Lean Meta in
run_meta do
  for (actual, different) in [
      (`mordellPlaneCurves_iff_effectiveMordell_plane, `StrongerR8),
      (`effectiveMordell_iff_mordellPlaneCurves_and_planeGenus, `StrongerR8),
      (`uniformBombieriLang_count_le_uniformMordellCount_degreeBound, `StrongerR9),
      (`uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound, `ExtraPremise),
      (`uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound, `MissingWindow),
      (`effectiveFaltingsCosets_jump_computable, `EffectiveFaltingsCosets.Statement),
      (`szpiroConjecture_constantComputable, `SzpiroConjecture.Statement)] do
    let ci ← getConstInfo actual
    let di ← getConstInfo different
    let some t := di.value? | throwError "missing comparison definition"
    if ← withTransparency .all (isDefEq ci.type t) then throwError "sensitivity test failed {different}"
    IO.println s!"DISTINCT|{actual}|{different}"
```

</details>

<details>
<summary><code>Inventory.lean</code></summary>

```lean
import DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let target := `DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges
  let archives : Array Name := #[`EffectiveFaltingsCosets, `SzpiroConjecture, `MordellPlaneCurves,
    `EffectiveMordell, `UniformBombieriLang, `UniformMordellCount]
  let modules := #[target] ++ archives
  let whitelist : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let render (names : Array Name) := String.intercalate "," (names.toList.map toString)
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let md := env.header.moduleData[idx.toNat]!
    unless md.constNames == md.constants.map (·.name) && !md.constants.isEmpty do
      throwError "incomplete module table {mod}"
    IO.println s!"MODULE|{mod}|{md.constants.size}|{md.extraConstNames.size}"
    for n in md.extraConstNames do
      IO.println s!"EXTRA|{mod}|{n}|{(env.find? n).isSome}"
      if (env.find? n).isSome && !md.constNames.contains n then
        throwError "unaccounted kernel entry {n}"
    for n in md.constNames.qsort Name.lt do
      let some ci := env.checked.get.find? n | throwError "missing kernel declaration {n}"
      unless env.getModuleIdxFor? n == some idx do throwError "owner mismatch for {n}"
      let kind := match ci with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .ctorInfo _ => "constructor"
        | .inductInfo _ => "inductive"
        | .recInfo _ => "recursor"
        | .quotInfo _ => "quotient"
      let axs := (← Lean.collectAxioms n).qsort Name.lt
      let localDeps := ci.getUsedConstantsAsSet.toArray.filter fun d =>
        (env.getModuleIdxFor? d).any fun mi => modules.contains env.header.moduleNames[mi.toNat]!
      IO.println s!"DECL|{mod}|{n}|{kind}|{isPrivateName n}|{render axs}|{render (localDeps.qsort Name.lt)}"
      if mod == target then
        unless axs.all whitelist.contains do throwError "target has unexpected axioms {n}: {axs}"
        unless !ci.isUnsafe && !ci.isPartial && kind != "axiom" do throwError "unexpected target declaration {n}"
  for mod in archives do
    let n := mod ++ `statement
    let some ci := env.checked.get.find? n | throwError "missing control {n}"
    unless ci.type.isConstOf (mod ++ `Statement) do throwError "wrong control type {n}"
    let axs := (← Lean.collectAxioms n).qsort Name.lt
    unless axs.contains `sorryAx do throwError "missed positive control {n}"
    IO.println s!"CONTROL|{n}|{render axs}"
```

</details>

<details>
<summary><code>AllPrint.lean</code></summary>

```lean
import DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges
import Lean

set_option format.width 1000
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges | throwError "missing target"
  let controls := #[`EffectiveFaltingsCosets.statement, `SzpiroConjecture.statement,
    `MordellPlaneCurves.statement, `EffectiveMordell.statement,
    `UniformBombieriLang.statement, `UniformMordellCount.statement]
  let names := env.header.moduleData[idx.toNat]!.constNames ++ controls
  for n in names.qsort Name.lt do
    elabCommand (← `(#print axioms $(mkCIdent n):ident))
```

</details>

<details>
<summary><code>Adversarial.lean</code></summary>

```lean
import DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4096

namespace EFCProbe
open EffectiveFaltingsCosets
open Arithmetic.VojtaInequality.EffectiveForm

private theorem iterPositive {f : ℕ → ℕ} (hf : ∀ x, 0 < f x) (n x : ℕ) (hn : 0 < n) :
    0 < f^[n] x := by
  cases n with
  | zero => omega
  | succ n => simpa only [Function.iterate_succ_apply'] using hf (f^[n] x)

private theorem jumpPositive {f : ℕ → ℕ} (hf : ∀ x, 0 < f x) (x : ℕ) : 0 < jump f x :=
  iterPositive hf _ x (iterPositive hf 99 x (by decide))

private theorem jumpsPositive {f : ℕ → ℕ} (hf : ∀ x, 0 < f x) (j : ℕ) :
    ∀ x, 0 < jump^[j] f x := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [Function.iterate_succ_apply']; exact jumpPositive ih

example : ∀ x, 0 < Arithmetic.VojtaEffective.vojtaConst x := by
  apply jumpsPositive (j := 7)
  intro x
  unfold baseBound
  positivity

private theorem computableAtZero (V : ℕ → ℕ) (h : ∀ j : ℕ, Computable (jump^[j] V)) :
    Computable V := by simpa only [Function.iterate_zero_apply] using h 0

example : Computable Arithmetic.VojtaEffective.vojtaConst :=
  computableAtZero Arithmetic.VojtaEffective.vojtaConst effectiveFaltingsCosets_jump_computable

example : Statement ↔ ExplicitWith Arithmetic.VojtaEffective.vojtaConst ∧
    Corollaries.LogCotangent.CosetListWith (fun g => ack 18 (g + 5)) (fun g d => ack 18 (g + d + 5)) ∧
    CutOutInWeight := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1.2, h.2.2⟩
  · rintro ⟨hExp, hList, hCut⟩
    exact ⟨hExp, ⟨effectiveFaltingsCosets_cutOutInWeight_implies_offCosets hCut, hList⟩, hCut⟩

-- The implication's logical pattern loses information on its coset branch.
example : (∃ h : ℕ, 0 < h ∧ h = 1) ∧ ¬ (∃ h : ℕ, 0 < h ∧ h = 2 ∧ h = 1) := by
  exact ⟨⟨1, by decide, rfl⟩, fun ⟨_, _, ha, hb⟩ => by omega⟩
end EFCProbe

open SzpiroConjecture in
example (d m : ℕ) : 72 ≤ Corollaries.szpiroFieldSharpConst Arithmetic.ExplicitConstantsForm.sharpConstant d m :=
  Nat.le_add_left _ _

open SzpiroConjecture in
example : Statement ↔ OverField ∧ OverRationals :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, szpiroConjecture_constantComputable, h.2⟩⟩

namespace PlaneProbe
open MordellPlaneCurves.Arithmetic
example (K : Type) [Field K] [NumberField K] (x : K) :
    MordellPlaneCurves.AbcStatement.absoluteLogHeight x = EffectiveMordell.AbcStatement.absoluteLogHeight x := rfl
example (Ω : Type) [Field Ω] [Algebra PlaneModel.AlgebraicNumbers Ω] (g : ℕ) :
    PlaneModel.Genus Ω g = EffectiveMordell.Arithmetic.PlaneModel.Genus Ω g := rfl
example (G : MvPolynomial (Fin 2) PlaneModel.AlgebraicNumbers) :
    PlaneModel.HasLargeHeight G = EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight G := rfl
example : ¬ PlaneModel.HasLargeHeight 0 := fun h => h.1.ne_zero rfl
example : ¬ (∀ x y : ℕ, x ≤ 0 → max x y ≤ 0) := fun h => (by decide : ¬ max 0 1 ≤ 0) (h 0 1 (by decide))
example : (MordellPlaneCurves.Statement → EffectiveMordell.Statement) ↔
    (MordellPlaneCurves.Statement → EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus) := by
  constructor
  · intro h p
    exact (h p).2
  · intro h p
    exact effectiveMordell_iff_mordellPlaneCurves_and_planeGenus.mpr ⟨p, h p⟩
end PlaneProbe

namespace GrowthProbe
open UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm
open UniformMordellCount.Arithmetic.CurveBounds

-- Resolve the actual private kernel declaration. No local definition of its predicate.
elab "auditedGood" : term =>
  pure (Lean.mkConst ((Lean.Name.num `_private.DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges 0) ++ `umcGood))

example : auditedGood (fun x : ℕ => x + 2) := ⟨fun _ _ h => Nat.add_le_add_right h 2, fun _ => le_rfl⟩
example : Monotone (id : ℕ → ℕ) ∧ ¬ auditedGood (id : ℕ → ℕ) :=
  ⟨monotone_id, fun h => (by decide : ¬ 0 + 2 ≤ 0) (h.2 0)⟩
example : ¬ (2 ≤ (id : ℕ → ℕ)^[99] 0) := by decide

private def dip (x : ℕ) : ℕ := if x = 0 then 4 else x + 2
example : (∀ x : ℕ, x + 2 ≤ dip x) ∧ ¬ auditedGood dip := by
  constructor
  · intro x
    by_cases hx : x = 0
    · subst x; decide
    · simp [dip, hx]
  · intro h
    exact (by decide : ¬ dip 0 ≤ dip 1) (h.1 (Nat.zero_le 1))
example : jump dip 0 = 402 ∧ jump dip 1 = 399 := by decide
example : ¬ Monotone (jump dip) := fun h => (by decide : ¬ jump dip 0 ≤ jump dip 1) (h (Nat.zero_le 1))

example (b : ℕ) : ack 23 (ack 20 (b + 5) + 1) ≤ degreeBound b :=
  uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound b _ le_rfl
example (b : ℕ) : ¬ (∀ s : ℕ, ack 23 (s + 1) ≤ degreeBound b) := by
  intro h
  exact (Nat.not_le_of_gt ((Nat.lt_succ_self _).trans (lt_ack_right 23 (degreeBound b + 1)))) (h (degreeBound b))
example : 1 ≤ ack 20 (0 + 5) :=
  (by decide : 1 ≤ 5).trans (Nat.le_of_lt (lt_ack_right 20 5))
end GrowthProbe
```

</details>

<details>
<summary><code>ChartProbe.lean</code></summary>

```lean
import DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ChartProbe
open UniformBombieriLang IntermediateField
open UniformBounds.GeneralPosition

private theorem finiteExtensionGeneralType (k E : Type) [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] : BirationalTypes.GeneralType k E := by
  classical
  let z : Fin 0 → E := Fin.elim0
  let D : Fin 0 → Derivation k E E := Fin.elim0
  refine ⟨IntermediateField.fg_top k E, 0, z, D, 1, 1, ?_, ?_, by decide, one_ne_zero, ?_, fun i => Fin.elim0 i⟩
  · refine ⟨algebraicIndependent_empty_type_iff.mpr (algebraMap k E).injective, ?_⟩
    intro s hs hzs
    apply Set.Subset.antisymm hzs
    intro a ha
    exact False.elim (hs.transcendental ⟨a, ha⟩ (Algebra.IsAlgebraic.isAlgebraic a))
  · exact Subsingleton.elim _ _
  · intro O _ _
    refine ⟨1, Fin.elim0, ?_⟩
    simp [Matrix.det_isEmpty]

private theorem singleCut (k : Type) [Field k] : CutOutInWeight 1 ({0} : Set (Fin 1 → k)) := by
  refine ⟨{MvPolynomial.X 0}, ?_, ?_⟩
  · intro A hA
    obtain rfl : A = MvPolynomial.X 0 := hA
    simp
  · ext x
    constructor
    · intro hx A hA
      obtain rfl : x = 0 := hx
      obtain rfl : A = MvPolynomial.X 0 := hA
      simp
    · intro h
      apply Set.mem_singleton_iff.mpr
      funext i
      fin_cases i
      simpa using h (MvPolynomial.X 0) (Set.mem_singleton _)

private theorem singleGeneral (k L : Type) [Field k] [Field L] [Algebra k L] (ξ : Fin 1 → L)
    (h : ∀ P : MvPolynomial (Fin 1) k, (∀ x ∈ ({0} : Set (Fin 1 → k)), MvPolynomial.eval x P = 0) →
      MvPolynomial.aeval ξ P = 0) : BirationalTypes.GeneralType k (adjoin k (Set.range ξ)) := by
  have hx := h (MvPolynomial.X 0) (by
    intro x hx
    obtain rfl : x = 0 := hx
    simp)
  have heq : ξ = 0 := by
    funext i
    fin_cases i
    simpa using hx
  subst ξ
  have hr : Set.range (0 : Fin 1 → L) = {0} := Set.range_const (ι := Fin 1)
  rw [hr, adjoin_zero]
  exact finiteExtensionGeneralType k _

private abbrev K0 (k : Type) [Field k] [CharZero k] := (⊥ : IntermediateField (adjoin ℚ (∅ : Set k)) k)

private theorem onePoint (k : Type) [Field k] [CharZero k] :
    points (K0 k : Set k) ({0} : Set (Fin 1 → k)) = {0} := by
  ext x
  constructor
  · exact fun h => h.1
  · intro hx
    obtain rfl : x = 0 := hx
    exact ⟨Set.mem_singleton 0, fun _ => (K0 k).zero_mem⟩

private theorem oneInsideWindow : 1 ≤ ack 20 (0+5) :=
  (by decide : 1 ≤ 5).trans (Nat.le_of_lt (lt_ack_right 20 5))

private theorem chartCount (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (hUBL : UniformBombieriLang.Statement) :
    (points (K0 k : Set k) ({0} : Set (Fin 1 → k))).encard ≤
      UniformMordellCount.Arithmetic.CurveBounds.degreeBound 0 := by
  apply uniformBombieriLang_count_le_uniformMordellCount_degreeBound hUBL
    0 k 1 1 (by decide) oneInsideWindow ∅
    (algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ k).injective) (K0 k)
  · simp only [K0, IntermediateField.rank_bot, Nat.cast_one, le_refl]
  · exact singleCut k
  · intro L _ _ ξ h
    exact singleGeneral k L ξ h

example (h : UniformBombieriLang.Statement) :
    (points (K0 (AlgebraicClosure ℚ) : Set (AlgebraicClosure ℚ))
      ({0} : Set (Fin 1 → AlgebraicClosure ℚ))).encard ≤
      UniformMordellCount.Arithmetic.CurveBounds.degreeBound 0 := chartCount _ h

example (k : Type) [Field k] [CharZero k] :
    (points (K0 k : Set k) ({0} : Set (Fin 1 → k))).encard = 1 := by rw [onePoint, Set.encard_singleton]

-- Removing the geometric condition allows an infinite chart at the very same parameters.
example (k : Type) [Field k] [CharZero k] :
    CutOutInWeight 1 (Set.univ : Set (Fin 1 → k)) ∧
      (points (K0 k : Set k) (Set.univ : Set (Fin 1 → k))).Infinite := by
  constructor
  · refine ⟨∅, ?_, ?_⟩ <;> simp
  · let f : K0 k → (Fin 1 → k) := fun a _ => a.val
    have hf : Function.Injective f := fun a b hab => Subtype.ext (congrFun hab 0)
    apply (Set.infinite_range_of_injective hf).mono
    rintro _ ⟨a, rfl⟩
    exact ⟨Set.mem_univ _, fun _ => a.property⟩
end ChartProbe
```

</details>
