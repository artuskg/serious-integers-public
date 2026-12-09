# Gate-B Lean audit 9 — W5-05, W5-07 and W5-08

**All three pinned modules pass compilation, kernel replay and dependency checks. The full Gate-A v2 bundles remain unsigned.** W5-05 proves the cubic diagonal obstruction and two archive projections. W5-07 derives four genuine Euler products under the archive’s Artin hypothesis. W5-08 proves the plane-height part of R8, the precise numerical bound for R9, and an entire-curve obstruction for the archive’s hyperbolicity predicate. The remaining mathematical obligations are identified below. [Four-layer rules](../../tools/spec_integrity_checklist.md#L10-L16) · [Promotion criteria](../../tools/spec_integrity_checklist.md#L35-L38)

| Module | Source lines | Public source theorems and lemmas | Toolkit `#print` names | All stored declarations | Compile exit / errors / warnings | Compile time | `leanchecker -v` exit / wall time |
|---|---:|---:|---:|---:|---|---:|---|
| [W5-05](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean) | 852 | **55** | 54 | **126** | 0 / 0 / 22 | 6.438 s | 0 / 22.45 s |
| [W5-07](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean) | 462 | **25** | 25 | **150** | 0 / 0 / 0 | 5.148 s | 0 / 22.23 s |
| [W5-08](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean) | 748 | **45** | 45 | **150** | 0 / 0 / 0 | 5.562 s | 0 / 22.60 s |
| **Total** | **2,062** | **125** | **124** | **426** | **0 errors / 22 warnings** | | **3 of 3 passed** |

The toolkit’s public axiom subprocesses each exited 0, in 3.810, 3.874 and 3.876 seconds respectively. The brief’s 854 and 458 lines differ from the Git blobs and the compiled copies. W5-05 also has a public `@[simp] lemma Bivariate.translateHom_apply`. The toolkit’s source parser skips the inline attribute. Both independent imported-environment checks included that lemma and reported `propext`, `Classical.choice` and `Quot.sound`. The toolkit automatically assigns a file-wide `[lean-direct]` when any archive import accompanies a clean public scan. The theorem classifications below use the actual types. [Missed lemma](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L37-L39) · *Parser* *(private archive)* · *Automatic tag* *(private archive)*

## Source custody and kernel evidence

The target commit was `372910c29229cdc2a99b91051ba2a5d35d179f3c`. For each target the SHA-256 below identifies the pinned Git blob contents, the working source before and after the audit, and the toolkit’s build copy. The object in the last column is the one replayed.

| Target | Bytes | Source SHA-256 | Replayed `.olean` SHA-256 |
|---|---:|---|---|
| W5-05 | 32,759 | `015c09e7b4d654482d5248180fcbc08273d456e9b436122fc19f70d774887e5c` | `46bb7b0712363cff23d93249e9c0bb2d37dc4d511624c3d49efd80ace7af8394` |
| W5-07 | 16,831 | `d1e2681a52cb63855e34970f776560f03466a27cc1abcd8e20c10ce666870d2f` | `b031a093aa92103244b8c39034cdca2e41502b4d35ab03a01ea7e8e349b5243f` |
| W5-08 | 28,939 | `62fb4fdaeea053e4c1fe0a64400a6ab970485b75f8bda2a4707b8d6584660e6e` | `8c359847a614a576aea6b4cc6566f7ead729b96fabd71d9aa638b231aed595fb` |

The release binary reported Lean `4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52`. The Mathlib checkout, dependency lock and provisioned closure manifest agreed on `d13f23b723b8a846827a245b89c10fc7d3f11612`. Its toolchain file specifies `leanprover/lean4:v4.34.1`. All 8,908 public `.olean` files on the toolkit’s eight package roots, including 8,530 in Mathlib, matched successful build receipts by SHA-256. Each candidate compiled in its own initially empty output directory. Each checker printed `replaying` followed by the corresponding module name. Replay covered the three target objects against the verified dependencies.

All eleven archive sources matched their Git blobs and the corresponding members of the local `statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. I rebuilt them in fresh scratch, checked the source copies and toolkit stamps, and compared every rebuilt object to the supplied cached object byte for byte. The archive modules used for W5-05 were `AbcInequalityRelative`, `EffectiveMordellSharp`, `EffectiveRoth` and `SharpMordellConjecture`. W5-07 used `ArtinHolomorphy` and `ExtendedRiemannHypothesis`. W5-08 used `MordellPlaneCurves`, `EffectiveMordell`, `UniformBombieriLang`, `UniformMordellCount` and `BombieriLangHeights`. [W5-05 imports](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L2-L6) · [W5-07 imports](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L2-L3) · [W5-08 imports](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L2-L6)

| Target | Stored theorem objects, including generated | Other kernel constants | Private-name constants | Axiom sets by number of declarations* |
|---|---:|---:|---:|---|
| W5-05 | 108 | 18 | 2 | 24 P, 7 PQ, 95 PCQ |
| W5-07 | 93 | 57 | 6 | 74 empty, 27 P, 7 PQ, 42 PCQ |
| W5-08 | 119 | 31 | 28 | 9 P, 50 PQ, 91 PCQ |

\* P = `propext`, C = `Classical.choice`, Q = `Quot.sound`. The scan enumerated `env.header.moduleData` by module index, checked `constNames` against the stored constants, verified kernel lookup and ownership, and accounted for the separate code-generation name tables. **All 426 declarations** were safe, total and free of `sorryAx` and custom axioms. `Lean.collectAxioms` and `#print axioms` agreed on each of them. A separate traversal starting from all 426 roots visited **76,512 distinct constants** through stored type and value dependencies, including imports. It reached **zero** of the eleven archived `.statement` placeholders. Each of the eleven named positive controls had type `Module.Statement` and reported **all three standard axioms plus `sorryAx`** in both scans. The transcripts agreed on all 437 names.

W5-05’s warnings comprise eight unreachable-tactic and eight unused-tactic notices, three `simpa` suggestions and three unused-variable notices. The latter name `hdeg` and `hN` in the divisibility lemma and `hs'` in the saddle bound. Cubic degree and nonzero diagonal enter the **degree** conclusion. The weaker divisibility sublemma has enough hypotheses without those two restrictions. [Divisibility](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L244-L256) · [Degree conclusion](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L372-L399) · [Saddle bound](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L581-L597)

## W5-05 — cubic contact, Padé and cover slopes

**Admit the two archive projections as `[lean-direct]` and the other 53 public lemmas as `[lean-helper]`.** The bivariate theorem proves the requested ordinary-derivative obstruction at every order. The pinned module supplies finite Padé and cover estimates. An effective irrationality measure and an archive slope transfer require further theorems. [Dispatched claims](web_ui_prompts/prompt_w5_05_6pro_front1_breakthrough_v2.md#L44-L54)

| Claim | Exact result and tests |
|---|---|
| **Bivariate diagonal floor** | For `P : ℚ[X][Y]`, an irreducible rational cubic `f`, a real root `a`, and `P(T,T) ≠ 0`, vanishing of **every ordinary mixed partial** with `i+j<h` gives both `f^h ∣ P(T,T)` over ℚ and `3h ≤ degree₀ P + degree₁ P`. The degrees are the actual coefficient-support supremum and outer natural degree. Taylor coefficients come from differentiation and nonzero factorials over ℝ. Diagonal specialization and separability give the power divisibility. The case `h=0` is allowed. [Definitions](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L54-L58) · [Taylor bridge and degrees](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L108-L132) · [Multiplicity](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L218-L245) · [Export](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L389-L399) |
| **Contact controls** | For `f=X³−2`, `P=f(X)f(Y)` has order at least two at the real cube root, nonzero diagonal `f²` and degree sum six. A scratch proof instantiated irreducibility, existence of the real root, both conclusions, and equality in the floor. For `P=Y−X` the file proves nonzero bivariate polynomial, order-one contact and zero diagonal. Scratch verified degree sum below three, a counterexample when only bivariate nonzeroness is required. [Equality case](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L406-L438) · [Excluded diagonal](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L440-L455) |
| **Padé and plastic cubic** | The first two rational Padé remainders and adjacent determinant are exact. The determinant is `−8(t−1)³`, nonzero at `128/125` and zero at `1`. The two integer cube residuals are `−253` and `−32259`. Separation uses positive `q,b`, a nonzero integer cross-product and an actual error below `1/(25q)` to give `24/25 < qb·abs(γ−p/q)`. Uniform approximants, denominator control and all-order error bounds needed for a subcubic irrationality exponent are outstanding. For the plastic cubic, `cubeLinear=cubeQuadratic=0` forces `b=c=0` over ℤ by descent. Pure constants survive, for example `(a,b,c)=(7,0,0)`. SymPy independently recovered those two coefficients by reducing `(a+bX+cX²)³` modulo `X³−X−1`. The rational trace identities, Cardano implication and determinant are algebraic helpers. [Finite certificates](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L461-L525) · [Separation](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L531-L550) · [Descent](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L603-L615) · [Coefficient obstruction](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L698-L716) |
| **Fermat covers** | The genus and tame-conservation formulas are rational identities. `m≥4` and `C≥1` imply `(m−1)C≥3` and exclude a coefficient at most two **for that envelope**. Scratch checked equality at `(4,1)` and failure of the floor at `(3,1)` and `(4,0)`. The conservation identity even holds at `e=0` by Lean’s totalized division. `fermat_bound_substitution` assumes `h=m·hu`, `hu≤Cd` and the discriminant inequality. `linear_envelope_slope_floor` quantifies over every real `r≥0`. Actual point heights may lie far below an upper envelope. Construction of a cover, control of local differents and a uniform implication to `SlopeTwoExplicit` or `SlopeOneExplicit` remain outside these exports. [Cover arithmetic](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L760-L801) · [Substitution and envelope](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L819-L849) · [Archive slope targets](../../statements_only/statements_only/AbcInequalityRelative.lean#L48-L65) |

**The two direct types.** `archive_mordell_projection` takes `EffectiveMordellSharp.Statement` to the actual all-degrees `Mordell` conjunct. Its coordinate-height bound multiplies the whole `H + fieldTerm K` by `δ^(2^420)`. `archive_sharp_line_projection` takes `SharpMordellConjecture.Statement` and `n≤s` to `LineHeightWith n s a a (ack 16 (s+5))` with `a=1+1/(s+1)`. The latter predicate retains a good-outside set, a split polynomial and a bound on the normalized difference-height of the roots. Its `bound` uses the prime log-norm sum and the log of the absolute field discriminant. At the permitted boundary `s=n=0`, scratch proved `LineHeightWith 0 0 a b B` for arbitrary coefficients because a number field cannot have degree at most zero. The use at larger parameters retains the field-degree condition. The geometric map from these bounds to relative abc coordinates is an additional obligation. [Both projections](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L803-L813) · [All-degrees formula](../../statements_only/statements_only/EffectiveMordellSharp.lean#L100-L105) · [Line-height formula](../../statements_only/statements_only/SharpMordellConjecture.lean#L391-L393) · [Constants](../../statements_only/statements_only/SharpMordellConjecture.lean#L665-L670) · [Field bound](../../statements_only/statements_only/SharpMordellConjecture.lean#L369-L373)

## W5-07 — Euler products, continuation and reciprocity

**Admit `archive_four_constituents` and `archive_erh_normalizer_nonzero_at_one` as `[lean-direct]`. The other 23 public theorems are `[lean-helper]` at their displayed interfaces.** Combining the four-constituent extraction with the product lemma yields a genuine direct corollary under the archived conjecture. The pole exclusion additionally needs a certified local estimate. [Archive Euler factors](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L51) · [Archive ERH](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L14)

- **Corrected quintic.** For `X⁵−X³+X²+X−1` in `(ZMod 13)[X]` the factors are `(X+4)(X−5)(X³+X²−6X+2)`. The file checks all thirteen possible cubic roots and refutes the proposed factorization already at zero. Scratch derived irreducibility of the cubic by the degree-three criterion. Independently, SymPy gave discriminant `1609` and Galois-group order `120` for the specified quintic. The stored `all_five_euler_identities` concerns an explicitly defined five-case table under `a²=a+1`. The file does not export a Galois-group computation or identify a Frobenius class of an actual extension with a row of that table. [Table](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L24-L88) · [Polynomial tests](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L104-L128)
- **Four constituents and product uniqueness.** The base is ℚ. Each supplied representation of `Gal(L/ℚ)` has a nontrivial finite-dimensional space, invariant-submodule irreducibility and nontrivial action. The factors must satisfy the archive’s exact `IsEulerFactor` at every height-one prime, including its inertia-invariant determinant condition. Under `ArtinHolomorphy.Statement` there are four entire functions with genuine `HasProd` of the inverse local factors at `Norm(v)^(−s)` for `Re(s)>1`. Scratch also chose the factors via the archive’s existence conjunct. `constituent_product_bridge` multiplies the three constituent products for `R` and the fourth for `J`. `productJ=productR·F₀` is definitional for constructed functions. The independent `LR,LJ` in `candidate_product_identity` satisfy the equality by **uniqueness** of their half-plane products. This uses all places and no division at a common zero. [Definitions](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L135-L150) · [Archive extraction](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L154-L178) · [Product proofs](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L182-L218)
- **Anti-vacuity.** The four indices may repeat the same representation. There is no distinctness, `3a,3b,4,5` dimension list, `A₅` identification or equality with the table factors. The standalone product interface admits `P=F=1`. In scratch the corresponding `EulerContinuation` on all of ℂ exists, while assigning `F=2` to the same Euler factors contradicts product uniqueness. A one-place test gives the genuine infinite-product limit `Norm(v₀)^(−s)` using an artificial factor at `v₀` and ones elsewhere. That test exercises the free interface and makes no `IsEulerFactor` assertion. The archived hypothesis supplies precisely the binding absent from these free examples. [Representation premises](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L156-L170) · [Continuation fields](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L220-L233)
- **Pole detector and sign.** `EulerContinuation` requires an open connected domain containing the right half-plane, meromorphy and equality to the Euler product there. `HasSimplePoleWithResidue` requires a nonzero residue, meromorphy and the punctured limit. In `genuine_continuation_excludes_simple_pole` the proof uses only the eventual bound on `‖(z−s₀)F(z)k‖` and the strict gap `B<‖r‖‖k‖`. The connectedness, archiving premises and membership of `s₀` constrain the interface but do no work in that limit argument. The file derives no continuation-uniqueness theorem, prime cutoff, or explicit-formula error budget. Scratch verified `F(z)=1/z` has residue `1` and achieves the bound `B=1` for `k=1`, so replacing the strict gap by equality would be false. The zero function fails that pole test. The stored `−L′/L` calculations give `+1` for `L=(z−s₀)⁻¹` and `−1` for `L=z−s₀` off the center. The integer `m>0` in `quantized_detector_gap` and its detector identity are inputs. A general order-`m` meromorphic factorization with a unit factor remains to be proved. [Punctured limit](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L230-L255) · [Gap hypotheses](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L257-L289) · [Continuation wrapper and signs](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L291-L331)
- **ERH and reciprocity.** The ERH export extracts an entire normalized zeta agreeing with `(s−1)ζ_K(s)` on the half-plane and nonzero at `1`. The reciprocity exports prove an ideal-span product identity from `bc=pq`, a natural-number norm-recognition step with distinct primes, three exact polynomial certificates, primality and negative arithmetic controls. Producing the claimed primes in a degree-12 number field, proving their absolute norms and their class-group equality, and proving a finite-twist converse are outstanding. [ERH](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L333-L345) · [Ideal algebra](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L349-L380) · [Certificates and controls](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L406-L459) · [Locked reciprocity target](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L403-L415)

## W5-08 — geometry, R8, R9 and the archive cone

**Admit the exact R8 reduction, archive predicate introductions, numerical R9 comparison and cone obstruction at the scopes below.** The genus comparison and the construction of an encoding for every eligible curve remain the two missing archive steps. Wiki B76 and B77 already identify the full implications as prose-derived. This audit supplies formal evidence for the listed components. [Existing wiki claims](../../wiki/pages/10-verified-building-blocks.md#L517-L523)

| Claim | Classification and scope |
|---|---|
| **R8** | `[lean-direct]`. The two `HasLargeHeight` predicates agree definitionally. `MordellPlaneCurves.Statement` gives `CurveHeights.Plane` by recovering a `Fin 2` point from its coordinates. Pairing this with the **archived** `PlaneGenus` gives `EffectiveMordell.Statement`. The full R8 arrow is equivalent to `MordellPlaneCurves.Statement → PlaneGenus`. The latter compares valuation-theoretic genus with a smooth curve’s differential genus over the algebraic closure. `valuation_genus_unique` is a `[lean-helper]` for that step, proving uniqueness for two valuation-genus witnesses given unbounded divisor degrees. The degree-four plane-genus arithmetic and the Hilbert polynomial also leave the comparison open. [R8 exports](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L16-L69) · [Numerical lemmas](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L205-L220) · [Archive genus type](../../statements_only/statements_only/EffectiveMordell.lean#L98-L107) |
| **K3 and the `E₈` chart** | `[lean-helper]`. Riemann–Roch parity and the bilinear Hodge decomposition assume the RR identity and strict negativity on the orthogonal complement. The even hyperbolic plane satisfies the model, while `diag(2,2)` violates the Hodge condition. For `w²=z³+xy⁵`, the file exhibits `(t²,1,0,t)` and `(0,1,t²,t³)`. Both satisfy the equation and avoid `[1:0:0:0]` since `y=1`. The first map is differentiable and injective, and `y=1` forces a weighted rescaling between its values to have scalar one. The bad map `(1,0,t²,t³)` satisfies the equation and hits the point at zero. An independent Jacobian check gives `∂(w²−z³−xy⁵)/∂x=−1` on the chosen chart and zero gradient at the bad point. The exported claims concern coordinate representatives. The projective quotient, resolution, K3 contraction, global smooth-locus pseudodistance and Kummer deletion census require separate geometry. [Lattice hypotheses and controls](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L71-L146) · [Coordinate maps and controls](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L149-L201) |
| **Two differentials and `GeneralType`** | `[lean-direct]` for the literal `Regular` and `GeneralType` introductions in `regular_one_of_local_expression`, `generalType_of_two_local_differentials` and the separate dimension-zero case. The one-dimensional proof supplies `n=1, m=1, z₀=z, g=f`, a normalized derivation `D z=1` and DVR regularity certificates for both `f` and `fz`. `[lean-helper]` for the geometric reductions `generalType_of_two_regular_forms` and `generalType_from_ratio_coefficients`. Both really conclude the archive’s `GeneralType k K`. The former requires independent Kähler forms, finite generation, a separating transcendence basis, evaluation on universal differentials, `ω₁=f dz`, `ω₂=zω₁` and local expressions at every eligible DVR. The ratio version requires a transcendence basis at `b/a` and `D₀(b/a)≠0`. The helpers do real work deriving nonzero coefficients and normalizing the derivation. Obtaining those inputs from `C.forms` or `2≤C.genus` is the missing geometric implication. Scratch verified that `Regular … 1 0` alone is satisfiable and that the two-form hypotheses exclude `f=0` and `z=0`. [Archive definition](../../statements_only/statements_only/UniformBombieriLang.lean#L39-L49) · [Witness](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L228-L270) · [Kähler and specialization cases](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L272-L330) · [Ratio normalization](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L353-L395) |
| **R9 count and numerical domination** | `[lean-direct]` for the `Count` projection and the comparison with the actual archived `degreeBound`. For `b≥2, σ≤5b`, `ack 23 (σ+1) ≤ ack (4b+21) (b+5) ≤ degreeBound b`. The middle comparison uses rows 24, 25 and 26. The last uses the archive’s 16 iterations of `jump`. The first inequality by itself is an arithmetic `[lean-helper]`. Scratch showed that removing all control of `σ` fails for every fixed `b`, by taking `σ=degreeBound b`. [Projection](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L398-L401) · [Row shifts](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L482-L501) · [Iteration](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L530-L549) · [Archived bound](../../statements_only/statements_only/UniformMordellCount.lean#L13-L20) |
| **R9 encoding** | `[lean-helper]` for `uniformBombieriLang_and_curveEncodings_implies_uniformMordellCount`. The extra premise supplies a `Nonempty (CurveCountEncoding F C)` for **every** curve of genus at least two. This includes a weight-bounded affine cutout, base/rank bounds, general type for every allowed specialization, and `ENat.card C.Point ≤ (points K X).encard`. The structure stores the cardinal inequality. Constructing an actual injection or an adequate chart assembly is still open here. Scratch showed that an empty `X` makes the specialization premise vacuous, but then the cardinal field forces `IsEmpty C.Point`. For any carried encoding, `Count` already forces finite point cardinality. The file supplies neither a nontrivial concrete encoding of an eligible curve nor its paired bad encoding. [Interface and proof](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L559-L603) · [Archive count](../../statements_only/statements_only/UniformBombieriLang.lean#L86-L101) · [Curve points and genus](../../statements_only/statements_only/UniformMordellCount.lean#L54-L64) |
| **Brody obstruction and controls** | `[lean-direct]`. Rescaled holomorphic discs give actual archive chains of arbitrarily small length between `f 0` and `f 1`. For a differentiable entire map into `S`, `f 0∉Δ` and `¬∃c, f 1=c•f 0` contradict `HyperbolicModulo S Δ`. On the literal `Brody.cone` with no equations, boundary `X₀` and exceptional polynomial `1`, `(1,z)` exhibits both failure of `HyperbolicModulo` and failure of `NoEntireCurve`. Adding the equation `X₁=0` gives a nonempty single projective point which satisfies `HyperbolicModulo` for **every** `Δ`. Scratch placed the nonconstant radial entire map `(exp z,0)` there and checked that taking `Δ=univ` always satisfies the predicate. These tests distinguish affine nonconstancy, projective nonradiality and the exceptional-locus condition. [Archive chain and separation](../../statements_only/statements_only/BombieriLangHeights.lean#L235-L244) · [Archive cone](../../statements_only/statements_only/BombieriLangHeights.lean#L281-L290) · [Chain construction](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L634-L670) · [Opposite cone controls](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L674-L744) |

## Gate-A signatures and same-file controls

All three files import the named archives directly. None imports its Gate-A v2 module. I separately compiled the three pinned v2 stubs unchanged and compared **every stored theorem type** in each target, including generated and private theorems, with **every** corresponding `Target_W5_*` body by Lean definitional equality. The result was zero literal matches for all six W5-05 targets, all three W5-07 targets and all five W5-08 targets. The six in W5-05 include alternatives. The dispatch prompts request standalone archive-importing files. The v2 specification separately requires a verbatim imported lock for locked credit. [v2 dispatch contract](gate_a_stubs/GATE_A_CONTRACTS_v2.md#L132-L157) · [W5-07 brief](web_ui_prompts/prompt_w5_07_6pro_front3_breakthrough_v2.md#L46-L56) · [W5-08 brief](web_ui_prompts/prompt_w5_08_6pro_geom_r8r9_breakthrough_v2.md#L54-L65)

- **W5-05.** The v2 bivariate target uses integral `MvPolynomial (Fin 2)`, the exclusion of all affine linear differences, support-wise bounds, and a real uniform power estimate on a unit box. The returned theorem uses nested rational polynomials, a nonzero diagonal and ordinary mixed derivatives. Its stronger divisibility conclusion is genuine. A representation change and the estimate-to-jet implication are still needed for the literal lock. There is also no single-orbit/archive-Roth bundle, whole cover contract or subcubic measure in the stored exports. [Locked bivariate type](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L642-L655) · [Other targets](gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L585-L640)
- **W5-07.** The constructions of the `F₁₂` ideal classes, twist-system/finite-cutoff witnesses and the combined ERH/packet/calibrated detector contract remain outside the exports. The returned file defines `EulerContinuation` and `HasSimplePoleWithResidue` but does not exhibit both required companion controls for either predicate in that file. The scratch tests establish falsifiability and expose the generic product specialization. They do not supply the missing same-file witnesses. [Locks](gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L403-L444) · [Predicates](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L220-L233) · [Same-file requirement](../../tools/spec_integrity_checklist.md#L13-L16)
- **W5-08.** The residual R8 premise is `PlaneGenus`. R9 needs the uniform encoding. The compact zero-distance/Kummer bundle is also absent. **The cone lock is derivable in full.** In an independent scratch theorem I reparametrized the curve by `z ↦ g(wz)`, produced short chains between `g 0` and `g w`, and applied the archive separation disjunction. Either endpoint outside the exceptional zero set suffices. Lean accepted the exact locked proposition with only the three standard axioms. This is a scratch corollary of the pinned proof. The pinned file exports the normalized endpoint obstruction and concrete cone examples. [Full arrow types](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L362-L376) · [Full cone quantifiers](gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L407-L420) · [Returned chain](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L634-L670)

The source, archive and lock checks preserve the pin. The scope tags in the index refer to each public theorem’s use in this audit.

## Wiki validation

Exactly one privacy-checked *verification entry* *(private archive)* was accepted by `python3 wiki/tools/submit_inbox.py`. Its SHA-256 is `67b5fdcc0d589c6e9ff667d08df489ab67b41af073f1748c62b25a3a8f407f9e`. After submission, `uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math` exited **0**. All nine attack checks, the arithmetic framework and the B13 SymPy certificate passed. The validator counted 19 pages, 41 Lean inventory rows, zero broken internal links, 50 valid ledger/archive pairs and 10 pending entries. The checkout was still at the audit pin at the final source-hash check.

## Public theorem index

The primary classifications are 2 direct and 53 helper for W5-05, 2 direct and 23 helper for W5-07, and 15 direct and 30 helper for W5-08. The two-form reductions retain their exact archive conclusion. The helper tag records the supplied geometric premises. The full cone proof in scratch has a separate provenance from these 125 exports.

<details>
<summary>All 125 public source declarations with their primary scope tags</summary>

| Source | Tag | Public theorem or lemma |
|---|---|---|
| [W5-05 L37](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L37) | `[lean-helper]` | `Bivariate.translateHom_apply` |
| [W5-05 L60](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L60) | `[lean-helper]` | `Bivariate.iterate_derivative_eval_zero` |
| [W5-05 L70](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L70) | `[lean-helper]` | `Bivariate.iterate_derivative_translate` |
| [W5-05 L82](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L82) | `[lean-helper]` | `Bivariate.iterate_derivative_eval_taylor` |
| [W5-05 L90](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L90) | `[lean-helper]` | `Bivariate.iterate_derivative_C_mul` |
| [W5-05 L100](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L100) | `[lean-helper]` | `Bivariate.bivariateShift_coeff` |
| [W5-05 L108](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L108) | `[lean-helper]` | `Bivariate.mixedPartialAt_eq_taylor` |
| [W5-05 L134](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L134) | `[lean-helper]` | `Bivariate.diagonal_shift_hom` |
| [W5-05 L139](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L139) | `[lean-helper]` | `Bivariate.reverse_base_shift_hom` |
| [W5-05 L144](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L144) | `[lean-helper]` | `Bivariate.natDegree_sum_bound` |
| [W5-05 L164](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L164) | `[lean-helper]` | `Bivariate.diagonal_degree_le` |
| [W5-05 L183](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L183) | `[lean-helper]` | `Bivariate.diagonal_X_pow_dvd` |
| [W5-05 L218](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L218) | `[lean-helper]` | `Bivariate.isotropic_diagonal_multiplicity` |
| [W5-05 L248](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L248) | `[lean-helper]` | `Bivariate.irreducible_cubic_pow_dvd` |
| [W5-05 L373](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L373) | `[lean-helper]` | `Bivariate.irreducible_cubic_degree_floor` |
| [W5-05 L389](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L389) | `[lean-helper]` | `Bivariate.bivariate_isotropic_diagonal_floor` |
| [W5-05 L402](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L402) | `[lean-helper]` | `Bivariate.diagonal_difference_vanishes` |
| [W5-05 L407](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L407) | `[lean-helper]` | `Bivariate.cubic_product_diagonal` |
| [W5-05 L417](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L417) | `[lean-helper]` | `Bivariate.cubic_product_isotropic` |
| [W5-05 L428](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L428) | `[lean-helper]` | `Bivariate.cubic_product_diagonal_degree` |
| [W5-05 L441](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L441) | `[lean-helper]` | `Bivariate.diagonal_difference_ne_zero` |
| [W5-05 L448](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L448) | `[lean-helper]` | `Bivariate.diagonal_difference_isotropic` |
| [W5-05 L466](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L466) | `[lean-helper]` | `Wave5PadeRing.first_cubic_remainder` |
| [W5-05 L471](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L471) | `[lean-helper]` | `Wave5PadeRing.second_cubic_remainder` |
| [W5-05 L477](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L477) | `[lean-helper]` | `Wave5PadeRing.first_adjacent_determinant` |
| [W5-05 L482](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L482) | `[lean-helper]` | `Wave5PadeRing.adjacent_nonzero_at_fixed_argument` |
| [W5-05 L487](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L487) | `[lean-helper]` | `Wave5PadeRing.fixed_rational_certificate` |
| [W5-05 L492](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L492) | `[lean-helper]` | `Wave5PadeRing.positive_pade_witness` |
| [W5-05 L495](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L495) | `[lean-helper]` | `Wave5PadeRing.second_pade_witness` |
| [W5-05 L498](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L498) | `[lean-helper]` | `Wave5PadeRing.no_exact_rational_root_in_first_witness` |
| [W5-05 L501](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L501) | `[lean-helper]` | `Wave5PadeRing.cardano_sound` |
| [W5-05 L509](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L509) | `[lean-helper]` | `Wave5PadeRing.plastic_trace_elimination_identity` |
| [W5-05 L514](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L514) | `[lean-helper]` | `Wave5PadeRing.plastic_trace_elimination` |
| [W5-05 L522](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L522) | `[lean-helper]` | `Wave5PadeRing.plastic_basis_determinant` |
| [W5-05 L531](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L531) | `[lean-helper]` | `PadeSoundness.adjacent_cross_nonzero` |
| [W5-05 L539](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L539) | `[lean-helper]` | `PadeSoundness.integer_abs_one_le` |
| [W5-05 L546](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L546) | `[lean-helper]` | `PadeSoundness.integer_linear_form_separation` |
| [W5-05 L582](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L582) | `[lean-helper]` | `PadeSoundness.saddle_identity` |
| [W5-05 L586](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L586) | `[lean-helper]` | `PadeSoundness.saddle_bound` |
| [W5-05 L614](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L614) | `[lean-helper]` | `Wave5PlasticInteger.plastic_norm_zero` |
| [W5-05 L666](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L666) | `[lean-helper]` | `Wave5PlasticInteger.square_69_obstruction` |
| [W5-05 L706](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L706) | `[lean-helper]` | `Wave5PlasticInteger.plastic_cube_coefficients_obstruction` |
| [W5-05 L764](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L764) | `[lean-helper]` | `Wave5CoverAlgebra.fermat_riemann_hurwitz_polynomial` |
| [W5-05 L769](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L769) | `[lean-helper]` | `Wave5CoverAlgebra.tame_boundary_conservation` |
| [W5-05 L773](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L773) | `[lean-helper]` | `Wave5CoverAlgebra.fermat_discriminant_slope_identity` |
| [W5-05 L778](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L778) | `[lean-helper]` | `Wave5CoverAlgebra.fermat_coordinate_slope_floor` |
| [W5-05 L784](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L784) | `[lean-helper]` | `Wave5CoverAlgebra.fermat_coordinate_slope_excludes_two` |
| [W5-05 L790](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L790) | `[lean-helper]` | `Wave5CoverAlgebra.fermat_full_ramification_witness` |
| [W5-05 L795](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L795) | `[lean-helper]` | `Wave5CoverAlgebra.fermat_unramified_witness` |
| [W5-05 L799](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L799) | `[lean-helper]` | `Wave5CoverAlgebra.canonical_ratio_witness` |
| [W5-05 L803](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L803) | `[lean-direct]` | `Wave5CoverAlgebra.archive_mordell_projection` |
| [W5-05 L808](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L808) | `[lean-direct]` | `Wave5CoverAlgebra.archive_sharp_line_projection` |
| [W5-05 L820](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L820) | `[lean-helper]` | `Wave5CoverAlgebra.fermat_bound_substitution` |
| [W5-05 L836](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L836) | `[lean-helper]` | `Wave5CoverAlgebra.linear_envelope_slope_floor` |
| [W5-05 L847](../lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean#L847) | `[lean-helper]` | `Wave5CoverAlgebra.gcd_profile_positive_and_negative` |
| [W5-07 L73](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L73) | `[lean-helper]` | `Wave5Front3.qA_mul_qB` |
| [W5-07 L78](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L78) | `[lean-helper]` | `Wave5Front3.one_sub_fifth` |
| [W5-07 L87](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L87) | `[lean-helper]` | `Wave5Front3.all_five_euler_identities` |
| [W5-07 L109](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L109) | `[lean-helper]` | `Wave5Front3.corrected_mod13_factorization` |
| [W5-07 L118](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L118) | `[lean-helper]` | `Wave5Front3.corrected_cubic13_has_no_root` |
| [W5-07 L122](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L122) | `[lean-helper]` | `Wave5Front3.original_claimed_mod13_factorization_is_false` |
| [W5-07 L156](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L156) | `[lean-direct]` | `Wave5Front3.archive_four_constituents` |
| [W5-07 L182](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L182) | `[lean-helper]` | `Wave5Front3.constituent_product_bridge` |
| [W5-07 L203](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L203) | `[lean-helper]` | `Wave5Front3.candidate_product_identity` |
| [W5-07 L235](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L235) | `[lean-helper]` | `Wave5Front3.residue_unique` |
| [W5-07 L243](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L243) | `[lean-helper]` | `Wave5Front3.exclude_simple_pole_of_punctured_bound` |
| [W5-07 L259](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L259) | `[lean-helper]` | `Wave5Front3.detector_gap` |
| [W5-07 L278](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L278) | `[lean-helper]` | `Wave5Front3.quantized_detector_gap` |
| [W5-07 L294](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L294) | `[lean-helper]` | `Wave5Front3.genuine_continuation_excludes_simple_pole` |
| [W5-07 L312](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L312) | `[lean-helper]` | `Wave5Front3.negative_log_derivative_pole_sign` |
| [W5-07 L324](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L324) | `[lean-helper]` | `Wave5Front3.negative_log_derivative_zero_sign` |
| [W5-07 L335](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L335) | `[lean-direct]` | `Wave5Front3.archive_erh_normalizer_nonzero_at_one` |
| [W5-07 L354](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L354) | `[lean-helper]` | `Wave5Front3.principal_pair_relation` |
| [W5-07 L367](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L367) | `[lean-helper]` | `Wave5Front3.prime_norm_recognition` |
| [W5-07 L406](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L406) | `[lean-helper]` | `Wave5Front3.certificate_one` |
| [W5-07 L418](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L418) | `[lean-helper]` | `Wave5Front3.certificate_two` |
| [W5-07 L430](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L430) | `[lean-helper]` | `Wave5Front3.certificate_three` |
| [W5-07 L445](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L445) | `[lean-helper]` | `Wave5Front3.certificate_primes` |
| [W5-07 L449](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L449) | `[lean-helper]` | `Wave5Front3.integrality_does_not_fix_quintic_norm` |
| [W5-07 L455](../lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean#L455) | `[lean-helper]` | `Wave5Front3.rational_constant_not_an_integral_coefficient` |
| [W5-08 L17](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L17) | `[lean-direct]` | `Wave5Geometry.planeModel_predicates_agree` |
| [W5-08 L23](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L23) | `[lean-direct]` | `Wave5Geometry.mordellPlaneCurves_implies_plane` |
| [W5-08 L38](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L38) | `[lean-direct]` | `Wave5Geometry.mordellPlaneCurves_and_planeGenus_implies_effectiveMordell` |
| [W5-08 L45](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L45) | `[lean-direct]` | `Wave5Geometry.r8_iff_planeGenus_arrow` |
| [W5-08 L57](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L57) | `[lean-helper]` | `Wave5Geometry.valuation_genus_unique` |
| [W5-08 L72](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L72) | `[lean-helper]` | `Wave5Geometry.even_of_k3_riemann_roch` |
| [W5-08 L80](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L80) | `[lean-helper]` | `Wave5Geometry.square_one_excludes_k3_RR` |
| [W5-08 L86](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L86) | `[lean-helper]` | `Wave5Geometry.hodge_orthogonal_decomposition` |
| [W5-08 L120](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L120) | `[lean-helper]` | `Wave5Geometry.hyperbolic_plane_even` |
| [W5-08 L124](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L124) | `[lean-helper]` | `Wave5Geometry.hyperbolic_plane_signature` |
| [W5-08 L128](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L128) | `[lean-helper]` | `Wave5Geometry.hyperbolic_plane_hodge` |
| [W5-08 L138](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L138) | `[lean-helper]` | `Wave5Geometry.positive_plane_even` |
| [W5-08 L142](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L142) | `[lean-helper]` | `Wave5Geometry.even_positive_plane_fails_hodge` |
| [W5-08 L159](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L159) | `[lean-helper]` | `Wave5Geometry.E8Model.chart_equation` |
| [W5-08 L164](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L164) | `[lean-helper]` | `Wave5Geometry.E8Model.entire_equation` |
| [W5-08 L169](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L169) | `[lean-helper]` | `Wave5Geometry.E8Model.entire_avoids` |
| [W5-08 L171](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L171) | `[lean-helper]` | `Wave5Geometry.E8Model.entire_injective` |
| [W5-08 L176](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L176) | `[lean-helper]` | `Wave5Geometry.E8Model.entire_differentiable` |
| [W5-08 L181](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L181) | `[lean-helper]` | `Wave5Geometry.E8Model.entire_weighted_nonconstant` |
| [W5-08 L187](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L187) | `[lean-helper]` | `Wave5Geometry.E8Model.rational_equation` |
| [W5-08 L192](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L192) | `[lean-helper]` | `Wave5Geometry.E8Model.rational_avoids` |
| [W5-08 L194](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L194) | `[lean-helper]` | `Wave5Geometry.E8Model.bad_control_equation` |
| [W5-08 L200](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L200) | `[lean-helper]` | `Wave5Geometry.E8Model.bad_control_hits` |
| [W5-08 L206](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L206) | `[lean-helper]` | `Wave5Geometry.plane_genus_formula_lower_bound` |
| [W5-08 L212](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L212) | `[lean-helper]` | `Wave5Geometry.plane_genus_at_least_three` |
| [W5-08 L218](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L218) | `[lean-helper]` | `Wave5Geometry.plane_hilbert_polynomial` |
| [W5-08 L231](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L231) | `[lean-direct]` | `Wave5Geometry.regular_one_of_local_expression` |
| [W5-08 L247](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L247) | `[lean-direct]` | `Wave5Geometry.generalType_of_two_local_differentials` |
| [W5-08 L275](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L275) | `[lean-helper]` | `Wave5Geometry.generalType_of_two_regular_forms` |
| [W5-08 L317](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L317) | `[lean-direct]` | `Wave5Geometry.generalType_of_empty_transcendence_basis` |
| [W5-08 L335](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L335) | `[lean-helper]` | `Wave5Geometry.independent_coefficients_ratio_nonconstant` |
| [W5-08 L357](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L357) | `[lean-helper]` | `Wave5Geometry.generalType_from_ratio_coefficients` |
| [W5-08 L399](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L399) | `[lean-direct]` | `Wave5Geometry.count_of_uniformBombieriLang` |
| [W5-08 L483](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L483) | `[lean-helper]` | `Wave5Geometry.ack23_linear_weight_le_base` |
| [W5-08 L542](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L542) | `[lean-direct]` | `Wave5Geometry.ack23_le_degreeBound` |
| [W5-08 L590](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L590) | `[lean-helper]` | `Wave5Geometry.uniformBombieriLang_and_curveEncodings_implies_uniformMordellCount` |
| [W5-08 L613](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L613) | `[lean-helper]` | `Wave5Brody.exists_short_disc_parameter` |
| [W5-08 L635](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L635) | `[lean-direct]` | `Wave5Brody.entire_short_chains` |
| [W5-08 L662](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L662) | `[lean-direct]` | `Wave5Brody.not_hyperbolicModulo_of_entire` |
| [W5-08 L684](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L684) | `[lean-direct]` | `Wave5Brody.affineEntire_mem` |
| [W5-08 L694](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L694) | `[lean-helper]` | `Wave5Brody.affineEntire_differentiable` |
| [W5-08 L698](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L698) | `[lean-helper]` | `Wave5Brody.affineEntire_nonradial` |
| [W5-08 L705](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L705) | `[lean-direct]` | `Wave5Brody.affineCone_not_hyperbolicModulo` |
| [W5-08 L714](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L714) | `[lean-direct]` | `Wave5Brody.affineCone_not_noEntireCurve` |
| [W5-08 L729](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L729) | `[lean-direct]` | `Wave5Brody.radialCone_hyperbolicModulo` |

</details>

<details>
<summary>Eleven byte-verified archive sources and objects</summary>

| Source | Source SHA-256 | Fresh and cached object SHA-256 |
|---|---|---|
| [AbcInequalityRelative](../../statements_only/statements_only/AbcInequalityRelative.lean) | `1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185` | `a43915a6ab1c8890aadb337b97d993259792be71f6b7b5b61462ef204259f10d` |
| [ArtinHolomorphy](../../statements_only/statements_only/ArtinHolomorphy.lean) | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` | `ccfe5073403cac155df53a91c29b936e92efb90655536eb012812bd384ccb1cf` |
| [BombieriLangHeights](../../statements_only/statements_only/BombieriLangHeights.lean) | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` | `4c9ca16123cb907b67f0fd17e5afffc75226be051ba7c29ce1122240222951d0` |
| [EffectiveMordell](../../statements_only/statements_only/EffectiveMordell.lean) | `ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a` | `3fd567810eb1710abc31ec9734dff6057939ab7f708830de21a40ab4c26c4d22` |
| [EffectiveMordellSharp](../../statements_only/statements_only/EffectiveMordellSharp.lean) | `4f9466274fd650396006e1d18a877d755c09e73ea7d721bc511311e0a1590566` | `cbc9e4d195a672772b7ba26429737f9151fd1e2b07e6b8054145de4eb220203a` |
| [EffectiveRoth](../../statements_only/statements_only/EffectiveRoth.lean) | `c7f5da17aac794d893f722db38bf2534de79d57581eecdd2e53d6f3cf576f548` | `fe17c0b98dbbcdc65be1e3c873780448bd8fd349f2f6ad9fd21a81f67f1adb48` |
| [ExtendedRiemannHypothesis](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean) | `babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f` | `d1d782acf246344d858137d9e624014438dcd53d45e51630183850081692f5ea` |
| [MordellPlaneCurves](../../statements_only/statements_only/MordellPlaneCurves.lean) | `c13055d5ae5ec9e3734edc6b80d12c4aab876976b381642a136bb65ffc3b9b47` | `5980036346ca781c50774f24f5eb816b113aad3b4460b671cbce102014e90c1a` |
| [SharpMordellConjecture](../../statements_only/statements_only/SharpMordellConjecture.lean) | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` | `bef694527e0183b9bd8b06af951e677da1bf7b3a138f593720c00ad1a0c111b8` |
| [UniformBombieriLang](../../statements_only/statements_only/UniformBombieriLang.lean) | `67d4daeeba9253703487c9841615dcdecb04a47f4baf911fb9728593e371ede4` | `50fe0c3fdef205d1925d0fbb223b64adf87d12d274beba6534efc3a6b73638ba` |
| [UniformMordellCount](../../statements_only/statements_only/UniformMordellCount.lean) | `9bc7b753e1190f9dcc3cfccf39de4b6b8d20393c76bd3db34edeb5b2646d1166` | `48bace15017da0382b30bbc130960ca307c1f44c89135f6d4d882aff9d54b338` |

</details>

## Reproduce the kernel checks and adversarial probes

The appendix embeds the six probes exactly as run. `Inventory.lean` emits the per-declaration transcript. `Locks.lean` compares complete stored theorem types. `Cubic.lean`, `Artin.lean`, `Geometry.lean` and `Edges.lean` contain the exact-type examples and the positive and negative controls. All six exited 0. The independently derived full cone theorem reported the three standard axioms, and the type-comparison calibration accepted that theorem and rejected an unrelated type.

From the repository root at the audit pin, the following commands write build outputs and extracted probes into a fresh `/tmp/` directory.

```sh
set -eu
audit_dir=$(mktemp -d /tmp/gateb9-replay.XXXXXXXX)
report=attacks/wave-05/gateb_lean_audit_w5_05_07_08_astra.md
export TMPDIR="$audit_dir" LEAN4341_WORK_DIR="$audit_dir/work" PYTHONDONTWRITEBYTECODE=1
lean_bin=$(python3 -B -c 'import runpy; print(runpy.run_path("tools/lean_4341_toolkit.py")["DEFAULT_LEAN_BIN"])')
export PATH="$(dirname "$lean_bin"):$PATH"
python3 -B - "$report" "$audit_dir" <<'PY'
import re, sys
from pathlib import Path
report, scratch = map(Path, sys.argv[1:])
probes = re.findall(r"<summary><code>(\w+\.lean)</code></summary>\n\n```lean\n(.*?)\n```", report.read_text(), re.S)
assert {n for n, _ in probes} == {"Inventory.lean", "Locks.lean", "Cubic.lean", "Artin.lean", "Geometry.lean", "Edges.lean"}
for name, body in probes:
    (scratch / name).write_text(body + "\n")
PY
for item in 5/Wave5_Front1_CubicPade_And_CoverSlope 7/Wave5_Front3_Artin_LogDeriv_And_Reciprocity 8/Wave5_Geom_K3ADE_R8R9_Brody
do
  slot=${item%%/*}
  mod=${item#*/}
  python3 tools/lean_4341_toolkit.py compile "attacks/lean_direct/$mod.lean" --out-dir "$audit_dir/build$slot" --timeout 480
done
export LEAN_PATH="$audit_dir/build5/lib:$audit_dir/build7/lib:$audit_dir/build8/lib:$audit_dir/work/lib:$audit_dir/work/pinned-deps"
for obj in "$audit_dir"/build*/lib/Wave5_*.olean
do
  leanchecker -v "$(basename "$obj" .olean)"
done
for src in attacks/wave-05/gate_a_stubs/GateA_W5_*_Spec_v2.lean
do
  stub=$(basename "$src" .lean)
  cp "$src" "$audit_dir/$stub.lean"
  lean -j2 --root="$audit_dir" -o "$audit_dir/$stub.olean" "$audit_dir/$stub.lean"
done
export LEAN_PATH="$audit_dir:$LEAN_PATH"
for probe in Inventory Locks Cubic Artin Geometry Edges
do
  lean -j2 --root="$audit_dir" "$audit_dir/$probe.lean" > "$audit_dir/$probe.log"
done
```

<details>
<summary><code>Inventory.lean</code></summary>

```lean
import Wave5_Front1_CubicPade_And_CoverSlope
import Wave5_Front3_Artin_LogDeriv_And_Reciprocity
import Wave5_Geom_K3ADE_R8R9_Brody
import Lean

set_option format.width 2000
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets := #[`Wave5_Front1_CubicPade_And_CoverSlope,
    `Wave5_Front3_Artin_LogDeriv_And_Reciprocity, `Wave5_Geom_K3ADE_R8R9_Brody]
  let archives := #[`AbcInequalityRelative, `EffectiveMordellSharp, `EffectiveRoth,
    `SharpMordellConjecture, `ArtinHolomorphy, `ExtendedRiemannHypothesis,
    `MordellPlaneCurves, `EffectiveMordell, `UniformBombieriLang,
    `UniformMordellCount, `BombieriLangHeights]
  let forbidden := archives.map (· ++ `statement)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let render (a : Array Name) := String.intercalate "," (a.toList.map toString)
  let mut roots : Array Name := #[]
  for mod in targets do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let md := env.header.moduleData[idx.toNat]!
    unless md.constNames == md.constants.map (·.name) && !md.constants.isEmpty do
      throwError "incomplete kernel table {mod}"
    IO.println s!"MODULE|{mod}|{md.constNames.size}|{md.extraConstNames.size}"
    for x in md.extraConstNames do
      if (env.checked.get.find? x).isSome && !md.constNames.contains x then
        throwError "unaccounted kernel constant {x}"
    for n in md.constNames.qsort Name.lt do
      let some ci := env.checked.get.find? n | throwError "missing declaration {n}"
      unless env.getModuleIdxFor? n == some idx do throwError "wrong owner {n}"
      let kind := match ci with
        | .thmInfo _ => "thm" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque" | .ctorInfo _ => "ctor" | .inductInfo _ => "inductive"
        | .recInfo _ => "rec" | .quotInfo _ => "quot"
      let ax := (← Lean.collectAxioms n).qsort Name.lt
      unless ax.all allowed.contains && !ci.isUnsafe && !ci.isPartial && kind != "axiom" do
        throwError "invalid target declaration {n}: {ax}"
      IO.println s!"ROW|{mod}|{n}|{kind}|{isPrivateName n}|{render ax}"
      elabCommand (← `(#print axioms $(mkCIdent n):ident))
    roots := roots ++ md.constNames
  for n in forbidden do
    let some ci := env.checked.get.find? n | throwError "missing control {n}"
    unless ci.type.isConstOf (n.getPrefix ++ `Statement) do throwError "wrong control {n}"
    let ax := (← Lean.collectAxioms n).qsort Name.lt
    unless ax.contains `sorryAx do throwError "missed positive control {n}"
    IO.println s!"CONTROL|{n}|{render ax}"
    elabCommand (← `(#print axioms $(mkCIdent n):ident))
  -- Walk the union of all target closures, including imported constants.
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  while let some n := pending.back? do
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      if forbidden.contains n || n == `sorryAx then throwError "reachable forbidden name {n}"
      let some ci := env.checked.get.find? n | throwError "unresolved transitive constant {n}"
      pending := pending ++ ci.getUsedConstantsAsSet.toArray
  IO.println s!"CLOSURE|{roots.size}|{seen.size}|0"
```

</details>

<details>
<summary><code>Locks.lean</code></summary>

```lean
import Wave5_Front1_CubicPade_And_CoverSlope
import Wave5_Front3_Artin_LogDeriv_And_Reciprocity
import Wave5_Geom_K3ADE_R8R9_Brody
import GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2
import GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2
import GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2
import Lean

set_option maxHeartbeats 0
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let pairs := #[
    (`Wave5_Front1_CubicPade_And_CoverSlope, `GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2),
    (`Wave5_Front3_Artin_LogDeriv_And_Reciprocity, `GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2),
    (`Wave5_Geom_K3ADE_R8R9_Brody, `GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2)]
  for (target, lock) in pairs do
    let data (n : Name) := env.header.moduleData[(env.getModuleIdx? n).get!.toNat]!
    let names := (data target).constants.filterMap fun c =>
      if c matches .thmInfo _ then some c.name else none
    let locks := (data lock).constNames.filter fun n => (n.getString!).startsWith "Target_W5_"
    for l in locks do
      let matches' ← liftTermElabM do
        let pred ← mkConstWithFreshMVarLevels l
        let expected ← unfoldDefinition pred
        let mut hits : Array Name := #[]
        for n in names do
          let hit ← withoutModifyingState do
            let t ← inferType (← mkConstWithFreshMVarLevels n)
            withTransparency .default (isDefEq t expected)
          if hit then hits := hits.push n
        pure hits
      IO.println s!"LOCK|{l}|{names.size}|{matches'}"
```

</details>

<details>
<summary><code>Cubic.lean</code></summary>

```lean
import Wave5_Front1_CubicPade_And_CoverSlope

open Polynomial Bivariate
noncomputable section
namespace AuditCubic

example (P : Polynomial (Polynomial ℚ)) (f : Polynomial ℚ) (a : ℝ) (h : ℕ)
    (hi : Irreducible f) (hd : f.natDegree = 3) (hr : aeval a f = 0)
    (hn : P.eval X ≠ 0)
    (hj : ∀ i j : ℕ, i + j < h →
      ((derivative^[i]) (((derivative^[j]) (realBivariateHom P)).eval (C a))).eval a = 0) :
    f ^ h ∣ P.eval X ∧ 3*h ≤ (P.support.sup fun j => (P.coeff j).natDegree) + P.natDegree :=
  bivariate_isotropic_diagonal_floor P f hi hd a hr h hn hj

private def f : ℚ[X] := X^3 - 2
private def P : BivQ := C f * (X^3 - 2)
private theorem irr : Irreducible f := by
  have h (x : ℚ) : x ^ 3 ≠ 2 := by
    intro h
    have e := congrArg (padicValRat 2) h
    rw [padicValRat.pow, show padicValRat 2 (2:ℚ) = 1 from padicValRat.self (by decide)] at e
    omega
  simpa [f, C_ofNat] using X_pow_sub_C_irreducible_of_prime (p := 3) (by decide) h

example : ∃ a : ℝ, Irreducible f ∧ f.natDegree = 3 ∧ aeval a f = 0 ∧
    IsotropicAt P a 2 ∧ (diagonalHom ℚ) P ≠ 0 ∧
    f ^ 2 ∣ (diagonalHom ℚ) P ∧ ((diagonalHom ℚ) P).natDegree = 6 ∧
    degree₀ P + degree₁ P = 6 := by
  let a : ℝ := (2 : ℝ) ^ ((3:ℝ)⁻¹)
  have ha : a ^ 3 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have df : f.natDegree = 3 := by unfold f; compute_degree!
  have root : aeval a f = 0 := by
    have hc : (aeval a : ℚ[X] →ₐ[ℚ] ℝ) 2 = 2 := map_ofNat _ 2
    simp [f, ha, hc]
  have hn : (diagonalHom ℚ) P ≠ 0 := by
    intro hz
    have d := cubic_product_diagonal_degree
    change ((diagonalHom ℚ) P).natDegree = 6 at d
    simp [hz] at d
  have hi : IsotropicAt P a 2 := cubic_product_isotropic a ha
  have hh := bivariate_isotropic_diagonal_floor P f irr df a root 2 hn hi
  refine ⟨a, irr, df, root, hi, hn, hh.1, cubic_product_diagonal_degree, ?_⟩
  have d0 : degree₀ P ≤ 3 := by
    unfold degree₀
    apply Finset.sup_le
    intro j _
    have prod : P = C f * X ^ 3 - C (2*f) := by
      simp only [P, mul_sub, map_mul, Polynomial.C_ofNat]
      ring
    rw [prod, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]
    split_ifs <;> (try simp [f]) <;> (try compute_degree!)
  have d1 : degree₁ P ≤ 3 := by
    unfold degree₁ P
    calc
      _ ≤ (C f : BivQ).natDegree + (X^3 - 2 : BivQ).natDegree := natDegree_mul_le
      _ ≤ 3 := by simp; compute_degree!
  omega

example (a : ℝ) :
    let Q : BivQ := X - C (X : ℚ[X])
    Q ≠ 0 ∧ IsotropicAt Q a 1 ∧ (diagonalHom ℚ) Q = 0 ∧ degree₀ Q + degree₁ Q < 3 := by
  dsimp only
  refine ⟨diagonal_difference_ne_zero, diagonal_difference_isotropic a, diagonal_difference_vanishes, ?_⟩
  have d0 : degree₀ (X - C (X : ℚ[X])) ≤ 1 := by
    unfold degree₀
    apply Finset.sup_le
    intro j _
    rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> (try simp) <;> (try compute_degree!)
  have d1 : degree₁ (X - C (X : ℚ[X])) ≤ 1 := by unfold degree₁; compute_degree!
  omega

example (h : SharpMordellConjecture.Statement) :
    ∀ s n : ℕ, n ≤ s → SharpMordellConjecture.Arithmetic.SmoothCurve.LineHeightWith n s
      (1 + 1/((s:ℝ)+1)) (1 + 1/((s:ℝ)+1)) (ack 16 (s+5)) :=
  Wave5CoverAlgebra.archive_sharp_line_projection h
example : EffectiveMordellSharp.Statement → EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell :=
  Wave5CoverAlgebra.archive_mordell_projection
example : Wave5PlasticInteger.cubeLinear 7 0 0 = 0 ∧ Wave5PlasticInteger.cubeQuadratic 7 0 0 = 0 := by
  norm_num [Wave5PlasticInteger.cubeLinear, Wave5PlasticInteger.cubeQuadratic]
example : Wave5PlasticInteger.cubeLinear 0 1 0 ≠ 0 := by decide
example : Wave5PadeRing.a1 1 * Wave5PadeRing.b2 1 - Wave5PadeRing.a2 1 * Wave5PadeRing.b1 1 = 0 := by
  rw [Wave5PadeRing.first_adjacent_determinant]; norm_num
example : (1 - 1 / (0 : ℚ)) + 1/0 = 1 := Wave5CoverAlgebra.tame_boundary_conservation 0
example : (4-1:ℚ)*1 = 3 ∧ (3-1:ℚ)*1 = 2 ∧ (4-1:ℚ)*0 = 0 := by norm_num
example (r : ℝ) (hr : 0 ≤ r) : (0 : ℝ) ≤ (4-1)*1*r ∧ (0 : ℝ) ≤ 1*r := by constructor <;> linarith

example (a b B : ℝ) : SharpMordellConjecture.Arithmetic.SmoothCurve.LineHeightWith 0 0 a b B := by
  intro F E _ _ _ _ _ P u f α S hF
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  omega

end AuditCubic
```

</details>

<details>
<summary><code>Artin.lean</code></summary>

```lean
import Wave5_Front3_Artin_LogDeriv_And_Reciprocity

noncomputable section
open Wave5Front3 Filter Topology Polynomial
namespace AuditArtin

example : (X^5-X^3+X^2+X-1 : (ZMod 13)[X]) =
    (X+4)*(X-5)*(X^3+X^2-6*X+2) := corrected_mod13_factorization
example : requestedF13.eval (9 : ZMod 13) = 0 ∧ requestedF13.eval 5 = 0 ∧
    requestedF13.eval 11 ≠ 0 := by norm_num [requestedF13]; decide

example : Irreducible correctCubic13 := by
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (p := correctCubic13)
  · have d : correctCubic13.natDegree = 3 := by unfold correctCubic13; compute_degree!
    simp [d]
  · intro t h
    apply corrected_cubic13_has_no_root t
    simpa [Polynomial.IsRoot, correctCubic13] using h

section
variable {L : Type} [Field L] [NumberField L] [Algebra ℚ L] [IsGalois ℚ L]
open NumberField IsDedekindDomain
example (h : ArtinHolomorphy.Statement) (V : Fin 4 → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (L ≃ₐ[ℚ] L) (V i)) (hV : ∀ i, Nontrivial (V i))
    (hi : ∀ i, ∀ W : Submodule ℂ (V i), (∀ g, ∀ x ∈ W, ρ i g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hn : ∀ i, ∃ g, ρ i g ≠ 1) :
    ∃ (P : Fin 4 → HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ) (F : Fin 4 → ℂ → ℂ),
      (∀ i v, ArtinHolomorphy.ArtinLSeries.IsEulerFactor (ρ i) v (P i v)) ∧
      (∀ i, Differentiable ℂ (F i)) ∧
      (∀ (i : Fin 4) (s : ℂ), 1 < s.re → HasProd
        (fun v => (P i v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (F i s)) ∧
      (∀ (s : ℂ), 1 < s.re → HasProd (localJ P s) (F 1 s * F 2 s * F 3 s * F 0 s)) := by
  classical
  have hex := fun i => (h ℚ L (V i) (ρ i) (hV i) (hi i) (hn i)).1
  choose P hP using hex
  obtain ⟨F, hF, hp⟩ := archive_four_constituents h V ρ hV hi hn P hP
  exact ⟨P, F, hP, hF, hp, (constituent_product_bridge P F hF hp).2.2.2⟩
end

private def ones : QPlace → ℂ → ℂ := fun _ _ => 1
private theorem onesprod (s : ℂ) : HasProd (localTerm ones s) (1:ℂ) := by
  change HasProd (fun _ : QPlace => (1:ℂ)⁻¹) 1
  simp only [inv_one]
  exact hasProd_one
example : EulerContinuation ones (fun _ => 1) Set.univ :=
  ⟨isOpen_univ, isConnected_univ, fun _ _ => Set.mem_univ _, (by fun_prop), fun s _ => onesprod s⟩
example : ¬ EulerContinuation ones (fun _ => 2) Set.univ := by
  intro h
  have he : (2:ℂ) = 1 := (h.euler 2 (by norm_num)).unique (onesprod 2)
  norm_num at he
example : HasSimplePoleWithResidue (fun z : ℂ => z⁻¹) 0 1 := by
  refine ⟨one_ne_zero, ?_, ?_⟩
  · fun_prop
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z ≠ 0 at hz
    simp [hz]
example : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖(z-0)*z⁻¹‖ ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ 0 at hz
  simp [hz]
example : ¬ HasSimplePoleWithResidue (fun _ => 0) 0 1 := by
  apply exclude_simple_pole_of_punctured_bound (k := 1) (B := 0) <;> simp
example (s z : ℂ) (h : z-s ≠ 0) :
    (z-s) * (-deriv (fun w : ℂ => (w-s)⁻¹) z / (z-s)⁻¹) = 1 ∧
    (z-s) * (-deriv (fun w : ℂ => w-s) z / (z-s)) = -1 :=
  ⟨negative_log_derivative_pole_sign s z h, negative_log_derivative_zero_sign s z h⟩
example : (∀ (_i : Fin 4) (s : ℂ), 1 < s.re → HasProd (localTerm ones s) (1 : ℂ)) ∧
    (∀ (s : ℂ), 1 < s.re → HasProd (localJ (fun _ => ones) s) (1 : ℂ)) := by
  have hp : ∀ (i : Fin 4) (s : ℂ), 1 < s.re → HasProd (localTerm ((fun _ : Fin 4 => ones) i) s) ((fun _ : Fin 4 => fun _ : ℂ => (1:ℂ)) i s) :=
    fun _ s _ => onesprod s
  refine ⟨hp, ?_⟩
  simpa [productJ, productR] using (constituent_product_bridge (fun _ => ones)
    (fun _ _ => (1:ℂ)) (fun _ => differentiable_const _) hp).2.2.2
example (F : ℂ → ℂ) (s r k : ℂ) (B : ℝ)
    (hb : ∀ᶠ z in 𝓝[≠] s, ‖((z-s)*F z)*k‖ ≤ B) (hg : B < ‖r‖*‖k‖) :
    ¬ HasSimplePoleWithResidue F s r := exclude_simple_pole_of_punctured_bound hb hg
example (D C k : ℂ) (m : ℕ) (hm : 0 < m) (h : D = (m : ℂ) * k + C) :
    ¬ ‖D‖ + ‖C‖ < ‖k‖ := fun hg => quantized_detector_gap m hm h le_rfl le_rfl hg
end AuditArtin
```

</details>

<details>
<summary><code>Geometry.lean</code></summary>

```lean
import Wave5_Geom_K3ADE_R8R9_Brody
import Lean
import GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2

noncomputable section
open Wave5Geometry Wave5Brody BombieriLangHeights.Arithmetic

namespace AuditGeometry
example : (MordellPlaneCurves.Statement → EffectiveMordell.Statement) ↔
    (MordellPlaneCurves.Statement → EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus) :=
  r8_iff_planeGenus_arrow
example : MordellPlaneCurves.Statement → EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus →
    EffectiveMordell.Statement := mordellPlaneCurves_and_planeGenus_implies_effectiveMordell
example (b σ : ℕ) (hb : 2 ≤ b) (hw : σ ≤ 5*b) :
    ack 23 (σ+1) ≤ UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[16]
      (fun x => ack (4*x+21) (x+5)) b := ack23_le_degreeBound b σ hb hw

open UniformBombieriLang.BirationalTypes in
example {k K : Type} [Field k] [Field K] [Algebra k K]
    (fg : (⊤ : IntermediateField k K).FG) (ω η : Ω[K⁄k])
    (hi : LinearIndependent k ![ω,η]) (z f : K) (D : Derivation k K K)
    (hz : IsTranscendenceBasis k (fun _ : Fin 1 => z)) (hd : D z = 1)
    (e : Ω[K⁄k] →ₗ[K] K) (he : ∀ u, e (KaehlerDifferential.D k K u) = D u)
    (hf : ω = f • KaehlerDifferential.D k K z) (hr : η = z • ω)
    (h1 : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
      (∀ c : k, algebraMap k K c ∈ O) → ∃ a u : O, ω = (a : K) • KaehlerDifferential.D k K (u : K))
    (h2 : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
      (∀ c : k, algebraMap k K c ∈ O) → ∃ a u : O, η = (a : K) • KaehlerDifferential.D k K (u : K)) :
    GeneralType k K ∧ f ≠ 0 ∧ z ≠ 0 := by
  refine ⟨generalType_of_two_regular_forms fg ω η hi z f D hz hd e he hf hr h1 h2, ?_, ?_⟩
  · intro h
    have hω : ω ≠ 0 := by simpa using hi.ne_zero (0 : Fin 2)
    exact hω (by simpa [h] using hf)
  · intro h
    simp [h] at hd

example {k K : Type} [Field k] [Field K] [Algebra k K] (D : Derivation k K K) :
    UniformBombieriLang.BirationalTypes.Regular (fun _ : Fin 1 => D) 1 (0 : K) := by
  apply regular_one_of_local_expression
  intro O _ _
  exact ⟨0, 0, by simp⟩

example (t : ℂ) : E8Model.entire t ≠ ![1,0,0,0] ∧ E8Model.rational t ≠ ![1,0,0,0] := by
  constructor <;> intro h <;> have eq := congrFun h (1 : Fin 4) <;>
    simp [E8Model.entire, E8Model.rational] at eq
example : E8Model.hitsSingularity 0 = ![1,0,0,0] ∧
    E8Model.Equation 1 0 0 0 ∧ ¬ E8Model.Equation 0 1 0 1 := by
  refine ⟨E8Model.bad_control_hits, ?_, ?_⟩ <;> norm_num [E8Model.Equation]

example (h : UniformBombieriLang.UniformPoints.PointBounds.Count)
    (F : Type) [Field F] [NumberField F] (C : UniformMordellCount.Arithmetic.SmoothCurve F)
    (e : CurveCountEncoding F C) : ENat.card C.Point ≠ ⊤ := by
  have hc := h e.k e.sigma e.N e.dimension_le e.t e.independent e.K e.rank_le e.X e.cutout e.general_type
  have hn : ENat.card C.Point ≤ (ack 23 (e.sigma+1) : ℕ) := e.card_le.trans hc
  intro ht
  simp [ht] at hn

example : ¬ Hyperbolic.HyperbolicModulo
    (Brody.cone (M := 1) (0 : ℂ) emptyEquations affineBoundary) ∅ := by
  simpa [affineCone, Brody.value] using affineCone_not_hyperbolicModulo
example (S : Set (Hyperbolic.Space 2)) : Hyperbolic.HyperbolicModulo S Set.univ := by
  intro p _ q _ _
  exact Or.inr ⟨Set.mem_univ _,Set.mem_univ _⟩
example (z : ℂ) : (![Complex.exp z, 0] : Fin 2 → ℂ) ∈ radialCone := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc := congrFun h (0:Fin 2)
    simp at hc
  · intro j
    simp [radialEquations, Brody.value]
  · exact ⟨0, by simp [affineBoundary, Brody.value]⟩
example : Differentiable ℂ (fun z : ℂ => (![Complex.exp z,0] : Fin 2 → ℂ)) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp
example : (![Complex.exp 0, 0] : Fin 2 → ℂ) ≠ ![Complex.exp 1, 0] := by
  intro h
  have e := congrFun h (0 : Fin 2)
  have he : (1 : ℝ) = Real.exp 1 := by
    have ec : (1 : ℂ) = Complex.exp 1 := by simpa using e
    have hcast : ((Real.exp 1 : ℝ) : ℂ) = Complex.exp 1 := by simp
    exact_mod_cast ec.trans hcast.symm
  linarith [Real.add_one_le_exp (1 : ℝ)]

theorem fullConeFromReturnedChains : GateA_W5_08_v2.Target_W5_08_ArchiveConeEntireCurveObstruction := by
  intro M r s θ E B h g hg hm hw H
  obtain ⟨w, hn, ho⟩ := hw
  let S := Brody.cone θ E B
  have hshort := entire_short_chains S (fun z : ℂ => g (w*z))
    (hg.comp (differentiable_const w |>.mul differentiable_id)) (fun z => hm (w*z))
  have h01 : ∀ ε > 0, ∃ L < ε, Hyperbolic.Chain S L (g 0) (g w) := by simpa using hshort
  rcases H (g 0) (hm 0) (g w) (hm w) h01 with ⟨c,hc⟩ | ⟨hz,hw'⟩
  · exact hn c hc
  · exact ho.elim (fun h => h hz) (fun h => h hw')
#print axioms fullConeFromReturnedChains
open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let rhs ← unfoldDefinition (← mkConstWithFreshMVarLevels `GateA_W5_08_v2.Target_W5_08_ArchiveConeEntireCurveObstruction)
  let lhs ← inferType (← mkConstWithFreshMVarLevels `AuditGeometry.fullConeFromReturnedChains)
  unless ← withTransparency .default (isDefEq lhs rhs) do throwError "exact cone control failed"
  let wrong ← inferType (← mkConstWithFreshMVarLevels `Wave5Geometry.r8_iff_planeGenus_arrow)
  if ← withTransparency .default (isDefEq wrong rhs) then throwError "unrelated control matched"
  IO.println "Exact target comparison controls passed."
end AuditGeometry
```

</details>

<details>
<summary><code>Edges.lean</code></summary>

```lean
import Wave5_Geom_K3ADE_R8R9_Brody
import Wave5_Front3_Artin_LogDeriv_And_Reciprocity
open Wave5Geometry Wave5Front3
open UniformBombieriLang.UniformBounds.GeneralPosition
open scoped Topology
noncomputable section
namespace EdgeCase
example (F : Type) [Field F] [NumberField F] (C : UniformMordellCount.Arithmetic.SmoothCurve F)
    (e : CurveCountEncoding F C) (he : e.X = ∅) : IsEmpty C.Point := by
  apply (ENat.card_eq_zero_iff_empty _).mp
  have b := e.card_le
  simpa [points, he] using b

example (k : Type) [Field k] (N : ℕ) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) :
    ¬ (∀ P : MvPolynomial (Fin N) k, (∀ x ∈ (∅ : Set (Fin N → k)), MvPolynomial.eval x P = 0) →
      MvPolynomial.aeval ξ P = 0) := by
  intro h
  have bad := h 1 (by simp)
  simp at bad

private def onePlace (v₀ : QPlace) (v : QPlace) (x : ℂ) : ℂ := by
  classical
  exact if v = v₀ then x⁻¹ else 1

example (v₀ : QPlace) (hq : (Ideal.absNorm v₀.asIdeal : ℂ) ≠ 0) :
    EulerContinuation (onePlace v₀) (fun s : ℂ => (Ideal.absNorm v₀.asIdeal : ℂ) ^ (-s)) Set.univ := by
  classical
  refine ⟨isOpen_univ, isConnected_univ, fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · have H : Differentiable ℂ (fun s : ℂ => (Ideal.absNorm v₀.asIdeal : ℂ) ^ (-s)) := by
      exact differentiable_id.neg.const_cpow (Or.inl hq)
    exact fun z _ => (H.analyticAt z).meromorphicAt
  · intro s _
    have H := hasProd_single (f := localTerm (onePlace v₀) s) v₀ (fun v hv => by simp [localTerm, onePlace, hv])
    simpa [localTerm, onePlace] using H

example (q : ℂ) (hq : q ≠ 1) : (fun s : ℂ => q ^ (-s)) 0 ≠ (fun s : ℂ => q ^ (-s)) (-1) := by
  simpa using hq.symm

example (b : ℕ) : ∃ σ, UniformMordellCount.Arithmetic.CurveBounds.degreeBound b < ack 23 (σ+1) := by
  let B := UniformMordellCount.Arithmetic.CurveBounds.degreeBound b
  exact ⟨B, (Nat.lt_succ_self B).trans (lt_ack_right 23 (B+1))⟩

end EdgeCase
```

</details>
