# U1 · Unbounded Vojta in Lean 4.34.1

**Decision.** The missing Lean definitions are now identified. Both relative-degree applications at [TARGET, lines 130–135](astra63_w23_w3_projected_counting_p_and_price5.md#L130-L135) typecheck against the pinned solution and replay in the kernel. The charge bound holds even for arbitrary number-field extensions. Least fields of definition and simultaneous Weil representatives exist under the stated hypotheses. The application to the particular moduli spaces still needs the comparisons in section 2. **No promotion** of (D), (C), (5) or finiteness. Rule 11 preparation, non-blind, one lineage, `[unchecked]` for specification alignment. Gate C and Gate D each remain +0/6 and +0/41.

Base `519e085614c0e728bd1a360860ed3ba0fe4126b1`. [U1 and adjoining items, lines 57–78](fable52_w23_w3_a2_price5_finiteness_3rd_fam_audit.md#L57-L78) are from the supplied untracked working file outside that base, SHA-256 `4830bb66064d95d63d19a47cc60a3c60b65c966b89c04648903c855fee475624`. TARGET SHA-256 `17354759019deaee00e4f64a2bb6e3f377d3630a53c0820036723d4e588bde53`. *UV* *(pinned Tier-1 external import)* denotes the frozen challenge. All other source and log coordinates below are relative to the retained evidence bundle, with `I` = `evidence/Inspect.log`, `Xtra` = `evidence/Extra.log`, `Sites` = `evidence/Sites.log` and Mathlib paths relative to `pinned/Mathlib/`.

## 1. LOAD-BEARING PROVED

### 1.1 What was compared

**EXACT-COMPUTED [equivalence | kernel_verified | instance]** for the proposition comparison, `exec: true`. The *manifest* *(pinned Tier-1 external import)* and the pinned source agree byte for byte on UV (`dc706e6e543595241c64ee08eafae88b99c327da906b2300b558e06ac8205b2a`) and its *JSON* *(pinned Tier-1 external import)* (`928fb9a4756f7d787122c5d98ef6878740adeba4429b9c16324a4ef1be1bec70`). The JSON selects `OAI.NumberTheory.Vojta.Unbounded.RelativeTruncatedHeight` and `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`. The theorem used in the proofs comes from that module (`src/OAI/NumberTheory/Vojta/Unbounded/RelativeTruncatedHeight.lean:16–30`). UV ends in `sorry` and was never a proof input.

In a separate environment `frozen/Outline.lean` preserves UV:1–283, names the proposition `RelativeTruncatedHeightInequality`, and takes the binder and conclusion from UV:285–298 without the proof suffix. `frozen/OutlineCheck.lean` compares against a second environment importing the solution. All 185 Vojta namespace entries have matching universe parameters and raw types, and the 111 entries with `ConstantInfo.value?` have matching raw values. This checks ordinary definitions, with theorem proofs excluded. The entire quantified expression is literally the solution proposition body. Against the **theorem type**, `rawType=false`, `Kernel.isDefEq=true`, and the named proposition also compares definitionally equal. `frozen/Difference.log` records three auxiliary proof references on one side and expanded instance dependencies on the other. No binder was dropped. See `frozen/OutlineCheck.log` final two lines and I:1–27,711–738. This is an interface comparison. No upstream proof audit was undertaken.

### 1.2 Arithmetic used by the two applications

Write $d_A=[A:\mathbb Q]$, $\delta_A=\log|\operatorname{discr}(A)|/d_A$, $Nw=|\mathcal O_E/w|$ and $B_u(A)=d_A^u(1+\delta_A)$. All fields in this arithmetic paragraph are number fields.

**Definition and instance trace** (`exec: true`, UV:148–152,262–271). `NumberField.discr A : ℤ` reduces to `Algebra.discr ℤ` on `RingOfIntegers.basis A`, the chosen free integral basis. It is the determinant of the trace pairing matrix. UV casts to reals and takes absolute value inside the real logarithm. `Module.finrank ℚ A` is natural-valued, cast to real for division and real exponentiation. `Ideal.absNorm` is quotient cardinality. See I:135–141,393–396,699–705,762–767,961–1080, Xtra:57–63, Sites:85–101 and `NumberTheory/NumberField/Discriminant/Defs.lean:36,75`.

For `[Algebra F E]` the actual `charge` term uses `NumberField.inst_ringOfIntegersAlgebra F E`, restricting the field map to integers. For $\mathbb Q$ this gives $\mathcal O_{\mathbb Q}\to\mathcal O_E$. On the identity specialization the integer algebra agrees by reduction with `Algebra.id (𝓞 E)`. `w : Primes E` is a nonzero prime ideal. For $q=w.\mathrm{asIdeal}$, $R=\mathcal O_F$, $S=\mathcal O_E$, $p=q.\mathrm{under}(R)$ is contraction by `Ideal.comap`. The prime branch of `q.ramificationIdx R` is the `.toNat` of the $S_q$-module length of $S_q/pS_q$. The fallback for a nonprime ideal is zero. The synthesized instances include `w.isPrime`, `Ideal.over_under`, Dedekind integers, module finiteness, the integer scalar tower and flatness via torsion-freeness. See I:94–116,125–134,806–820,847–877, `NumberTheory/NumberField/Basic.lean:212–216` and `RingTheory/RamificationInertia/Ramification.lean:52–60,86,186,245`.

**LEAN-CERTIFIED [theorem | kernel_verified | universal]**, `exec: false` for the symbolic results, `exec: true` for the verification receipts. Probe theorem names below have prefix `U1.`. Exact types and axioms are in `checks/core/axiom.log:1–46`.

* `costQ` proves $B_u(\mathbb Q)=1$ for **every real** $u$, using `Rat.numberField_discr` and `Module.finrank_self`. UV itself still quantifies over $u>0$.
* `chargeSelf` proves $\operatorname{charge}(E,E)=0$ for the identity algebra. `Ideal.ramificationIdx_eq_one` applies by unramifiedness, so each summand vanishes. The statement does not quantify over a separately supplied self-algebra.
* `eMultiplicity` identifies $e_w$ with the multiplicity of $q$ in $pS$. `eRat` proves $e_w(\mathcal O_{\mathbb Q})=e_w(\mathbb Z)$ using the surjective integer map, formal unramifiedness and the tower formula. Both are mathematical identifications beyond unfolding.
* `localDifferent`, `finiteCharge`, `chargeBound` and `chargeRat` prove, for **every** $F\to E$,
  \[
  \operatorname{charge}(F,E)
  =\frac{\sum_w(e_w-1)\log Nw}{d_E}\le\delta_E,
  \qquad \operatorname{charge}(\mathbb Q,E)\le\delta_E.
  \]
  The relative index is at most the absolute index. Thus $q^{e_w-1}$ divides the absolute different by `pow_sub_one_dvd_differentIdeal`. Only finitely many primes can contribute since that ideal is nonzero. Pairwise coprimality gives divisibility for their product. Its norm is at most the absolute value of the discriminant by `absNorm_differentIdeal`. Positivity permits logs, $e_w\ge1$ justifies moving subtraction through the cast, and division is by $d_E$. This includes wild primes and makes no equality claim.

Proof locations are `code/U1Arithmetic.lean:12–20,22–39,43–89`, `RingTheory/DedekindDomain/Different.lean:742` and `NumberTheory/NumberField/Discriminant/Different.lean:43`. In particular the inequality does not rely on the zero-by-default behavior of an infinite-support `finsum`.

### 1.3 Point field and both quantified cuts

**LEAN-CERTIFIED [theorem | kernel_verified | universal]** for degrees, `exec: false`. UV:126–131,277–281 and I:79–90,270–279,706–710 give `pointField F P` as the intermediate field in $E$ generated over $F$ by the image of the residue field at the support of $P:\operatorname{Spec} E\to X$. The map comes from `Scheme.stalkClosedPointTo` then `Scheme.descResidueField`. `pointField_le_iff` tests descent of the underlying scheme point to an intermediate field. For a $K$-point over $E$, `pointField_adjoin` describes the same join using `Comparison.points`. No equality with the field $M$ of the original marked object is needed.

* `degreeSelf` gives $[\operatorname{pointField}(E,P):E]=1$ for **any** field $E$ and such $P$. The upper bound comes from the top intermediate field, the lower bound from positive rank.
* `degreeRat` gives $[\operatorname{pointField}(\mathbb Q,P):\mathbb Q]\le d_E$ for any number field $E$. For number fields $M,K$ realized as intermediate fields of a common characteristic-zero field, $E=M\vee K$, $f=d_M\le R$, `capOfProduct` and `capCompositum` give $d_E\le f d_K\le\lceil R d_K\rceil$ via `IntermediateField.finrank_sup_le`. For number field $K$ and real $R>0$, `capPositive` gives $1\le\lceil R d_K\rceil$ with natural ceiling. No disjointness is required. See `code/U1Applications.lean:13–37` and Sites:149–160 for the inclusion and composed degree terms.

**LEAN-CERTIFIED [implication | kernel_verified | class]**, `exec: false`. `applySelf` and `applyRat` take the abstract UV proposition (`code/U1Applications.lean:39–79`). `linkedSelf` and `linkedRat` supply the pinned theorem directly (`code/U1Linked.lean:13–39`, `checks/core/axiom.log:167–225`). In each case fix a number field $K=k_0$, an integral `Scheme.{0}` $X$, smooth proper $\pi:X\to\operatorname{Spec} K$, ideal data $D$ with `HasNormalCrossings`, an object $L$ with `IsLine L` and `Big π L`, any counting model $N$ and $\eta>0$. Fix $R>0$ up front in the second case. Write $n(P)=\operatorname{count}(N,D.\mathrm{support},P)$.

Each case supplies **one closed $Z\ne X$ containing $D.\mathrm{support}$ before either height is chosen**. For every pair of Weil representatives $h_{KD},h_L$ of `logCanonicalBundle π D` and $L$, there is a real $C$ uniform in all number fields $E$ over $K$, $P:\mathrm{Pt}\ \pi\ E$, embeddings $\sigma:E\hookrightarrow_K\overline K$ and $x:\mathrm{AlgPt}\ \pi$ with `x.val = spMap σ.toRingHom ≫ P.val` and `supp P.val ∉ Z`. At $u=1/4$ the conclusions are

1. $F=E$, $b=1$ gives $h_{KD}(x)\le n(P)+\eta h_L(x)+C B_{1/4}(E)$.
2. $F=\mathbb Q$, $b=\lceil R d_K\rceil$, assuming $d_E\le b$, gives $h_{KD}(x)\le n(P)+\delta_E+\eta h_L(x)+C$. The compositum bound discharges that premise when $f\le R$.

UV requires `[Algebra F E]` and `[Algebra K E]` without a map between $F$ and $K$ or a tower relating them. In UV, $Z$ precedes even $u$, while $C$ follows it. The two choices of $b$ can yield different $Z,C$. There is no sign assumption on $C$. One can enlarge it to $\max(C,0)$ before bounding the cost since $\delta_E\ge0$. Sites:107–160 checks the actual $\eta=1/(2a l)$ terms for $a,l>0$ and the compositum inclusion. These last site checks are elaborations, with the quantified proofs in the named modules.

### 1.4 Geometric interfaces

**EXACT-COMPUTED [equivalence | unchecked | instance]** for the reading of the pinned elaborations, `exec: true`. Here “reduces” names a definition. A named comparison is a separate theorem. I:28–78 and Xtra:45–56 are signature evidence for the comparison library. Only uses in the replayed probes below have a new proof receipt.

* **Scheme hypotheses** (UV:286, I:142–209, Xtra:95–109,124–132). `Smooth π` and `IsProper π` are caller-supplied typeclasses. Smoothness tests `RingHom.Smooth` on every affine `appLE` into an affine of the base. With the algebra induced by that map this is `Algebra.Smooth`, formal smoothness and finite presentation. Here formal smoothness uses projective Kähler differentials and subsingleton `H1Cotangent`. Properness extends `IsSeparated` (closed-immersion diagonal), `UniversallyClosed` and `LocallyOfFiniteType`. `instQuasiCompactOfUniversallyClosed` supplies quasi-compactness. Projectivity is extra. `IsIntegral X` requires nonemptiness and domain sections on each nonempty open. See `AlgebraicGeometry/Morphisms/Smooth.lean:62`, `RingTheory/RingHom/Smooth.lean:74`, `RingTheory/Smooth/Basic.lean:70–72,540` and `AlgebraicGeometry/Morphisms/Proper.lean:42`.
* **Modules and pullback** (UV:23–40,218–220, I:210–226,265–269,280–289, Xtra:64–71,90–94,113–119,130–132,152–166). `X.Modules` means `SheafOfModules X.ringCatSheaf`. `IsLine` requires an isomorphism to the unit on an open neighborhood of every point. `instModuleOStalk` uses the underlying presheaf stalk action. `Generates` tests the span of a germ. `pb f L` applies `Scheme.Modules.pullback f` to $L$. This is the chosen left adjoint of sheaf pushforward for `f.toRingCatSheafHom` induced by `f.c`. The internal witness is `SheafOfModules.instIsRightAdjointPushforward`. `SheafOfModules.pullbackIso` identifies it **up to isomorphism** with forget, presheaf pullback, then sheafification. `restrictSection` uses the adjunction on the generic-fibre identification. See Sites:35–51, `AlgebraicGeometry/Modules/Sheaf.lean:182–188` and `Algebra/Category/ModuleCat/Sheaf/PullbackContinuous.lean:53,79–110`.
* **Tensor** (UV:42–47, I:227–264,290–295,778–789,3145, Xtra:72–89). `PresheafOfModulesOfCommRing.monoidalCategoryStruct` supplies the objectwise module tensor over $\Gamma(U,\mathcal O_X)$. Restrictions send pure tensors to tensors of the restrictions with scalars restricted along the ring map. UV then applies `PresheafOfModules.sheafification` over the identity of `X.ringCatSheaf.obj`, using local injectivity and surjectivity of the identity, the locally bijective criterion and weak sheafification in additive groups. `tensorPow` starts at the unit and tensors on the right $n$ times. No equality of global sections with the tensor of global sections follows. See `Algebra/Category/ModuleCat/Presheaf/Monoidal.lean:42–60,96` and `Algebra/Category/ModuleCat/Presheaf/Sheafification.lean:54,125`.
* **Dimension and Big** (UV:49–58, I:142–145,296–306,739–743,765–767,1108). `topologicalKrullDim X` uses the scheme carrier topology and `Order.krullDim` on irreducible closed subsets, the supremum of lengths of strict chains in `WithBot ℕ∞`. See `Topology/KrullDimension.lean:40` and `Order/KrullDimension.lean:80`. `Big π L` requires some natural $d$ equal after coercion to that dimension and some natural $c$ with $n^d\le c\,h^0(L^{\otimes n})$ **frequently** at infinity, i.e. for arbitrarily large natural $n$. Here $h^0$ is `Module.finrank` with the $K$-action from `ΓSpecIso.inv` and `π.appTop` by `Module.compHom`. Finite rank and the dimension comparison must be justified when using a Hilbert polynomial. For a line represented by the module, `Comparison.Represents.big_iff` on a proper integral scheme in characteristic zero offers another test, a regular section of a positive power with nonempty affine unit locus.
* **Crossings** (UV:62–81, I:193–209,307–320,744–745,756–761, Xtra:49–54,108–110,135–151). `idealAt` is the supremum of the germ images of affine ideals. `Crossing` requires a finite injective family generating the maximal ideal with cardinality equal to `ringKrullDim`, and the ideal generated by a product from an injectively indexed subfamily. The empty product gives the unit ideal. `HasNormalCrossings` requires this at a point above each $x$ on some étale $Y\to X$ (affine maps formally étale and finitely presented, Sites:65–84), using `D.comap`, the kernel for the pulled-back closed subscheme. `HasSimpleNormalCrossings` tests every stalk on $X$ itself. On smooth proper integral $X$ over a characteristic-zero field, `Comparison.normalCrossings_iff` requires both `Geometry.NC π D.support` and `D = vanishing D.support`. Keeping the reduced ideal matters.
* **Log-canonical line** (UV:83–122, I:321–367,752–755). `LineOf D` has a global section whose local coefficient in a stalk trivialization is a non-zero-divisor generating `idealAt D`. `Canonical` requires a line which is the top exterior power of a locally free rank-$n$ sheaf of relative differentials. The definitions impose universal properties for derivations and natural alternating maps. `IsLogCanonicalBundle` asks for an isomorphism with the tensor of the canonical line and this boundary line, hence the positive boundary sign. `logCanonicalBundle` itself uses `Classical.epsilon`. Its specification needs existence. `Comparison.Represents` means a nonempty isomorphism to the corresponding bridge sheaf. Its `pull`, `mul` and `pow` signatures transport those operations.

**LEAN-CERTIFIED [implication | kernel_verified | class]**, `exec: false`. `ncOfSimple` uses the identity étale map and `comap_id`. `bigAlong` proves `Big` for any $\pi$ over a field from the dimension equality and $n^d\le c\,h^0(L^{\otimes mn})$ for all $n\ge n_0$, with $m>0$ and natural $d,m,c,n_0$. It uses constant $m^dc$ at indices $mn$ (`code/U1Bounds.lean:88–105`). For a smooth proper integral scheme over a number field and NC ideal $D$, `logSpec` proves the chosen module satisfies `IsLogCanonicalBundle` **and** `IsLine` using `Comparison.logCanonical_iff` and `Comparison.represents_logCanonicalBundle` (`code/U1Witness.lean:54–57`).

### 1.5 Least descent, heights and points are separate tests

**LEAN-CERTIFIED [theorem | kernel_verified | class]**, `exec: false`. These witnesses use additional pinned OAI declarations. They are separate from the two applications of the trusted external import. They supply no new admission of those declarations to the project.

1. **Least descent** (UV:137–146, I:30–34,376–392,790–794, `code/U1Witness.lean:17–39`). For any field $K$ and $x:\mathrm{AlgPt}\ \pi$, a `FieldOfDefinition x` contains a number field $F\subseteq\overline K$ finite over $K$ and a genuine $F$-point descending $x$. `least` gives $F\le J$ for *every* intermediate $J$ and $J$-point extending to $x$, including infinite $J$. This is least under inclusion. `sameField` follows by antisymmetry, and `uniqueDescent` gives subsingleton of the whole structure by `Comparison.fieldOfDefinition_subsingleton`. **Existence** is separate. For number field $K$ and proper $\pi$, `descentExists` uses `Comparison.field` and `descentField` proves `pointField K x.val = P.F` for every such descent $P$. For every number field $E/K$ and $P:\mathrm{Pt}\ \pi\ E$, `liftExists` gives some $\sigma,x$ satisfying the UV equality, even without properness. The signature of `support_lift` at I:88–90 also identifies the two supports under this equality.
2. **Weil** (UV:180–249, I:447–577). The model is proper over all of $\mathcal O_K$, with generic-fibre pullback, extended line and identification. The coordinates are arbitrary stalk bases. The Hermitian scale is positive, conjugation-invariant and continuous in local frames over each complex base map with pointwise affine topology. Unlike counting, the finite term uses the **completed** valuation ring `Ov w`. `IsOrder` tests every extension and local frame, with valuation of vector divided by frame value equal to `WithZero.exp (-n)`. `ord` is another epsilon. The formula sums $\log Nw$ times these orders, subtracts the infinite-place logarithms of scale times absolute value weighted by `w.mult`, then divides by the absolute degree of the point field used in that formula. `Weil L h` asks for one model, coordinates, metric and uniform $C$ with $|h(x)-\mathrm{formula}(P.\mathrm{desc},1)|\le C$ for **all** $x$ and **all** descents $P$.
3. **Non-vacuity of Weil** (I:46–57,609–662, `code/U1Witness.lean:51–64`). For proper integral $X$ over a number field, `lineWeil` derives `WeilFacts π L` for every line from `Comparison.arithmetic`. This includes model and metric existence, `OrderFacts` (unique extensions, characterized orders and finite support for nonzero vectors), exact height through the support, existence and bounded difference of representatives. The test vector $1$ is nonzero. With smoothness and NC, `heightsExist` produces the pair $h_{KD},h_L$ simultaneously, without needing bigness. `Comparison.Represents.weil` compares with the OAI predicate `Geometry.IsWeilHeight`. Identifying the specific Hodge heights is another step.
4. **Outside the cut** (`code/U1Outside.lean:7–25`). For any proper $\pi$ over any field and closed $Z\ne X$, `outside` gives an algebraic point supported outside $Z$ by surjectivity after base extension to $\overline K$ and `SFT.exists_ratPt_mem` on the inverse image of the complement. This excludes an empty complement on algebraic points. It gives neither a prescribed marked object nor a point within a specified degree cap. It is independent of the height-existence test.

### 1.6 Counting and the remaining numerical implications

**Definition trace** (`exec: true`, UV:151–178, I:397–446,768–777). `CountingModel π` has finite $S_0$, a proper model over the $S_0$-integers (integral outside $S_0$) and a generic-fibre pullback square via $j$. `Good` excludes exactly the primes contracting into $S_0$. `Hit` requires goodness and an extension of $jP$ over the valuation subring **in $E$ itself**, with closed point in the closure of $j(D)$. The sum counts each hit once with weight $\log Nw/d_E$. See `Comparison.good_iff`, `hit_iff` and `count_eq` at I:65–78.

**LEAN-CERTIFIED [implication | kernel_verified | class]**, `exec: false`.

* `countsExist` and `reductions` (`code/U1Witness.lean:43–49`, I:578–593,688–698) use `Comparison.arithmetic`. For proper integral $X$ over a number field, any prescribed finite $S_0$ admits a counting model with integral total space and flat map. Every such counting problem, even for an arbitrary counting model, has unique extensions at good primes and finitely many hits for closed $D'$ when the point's support is outside $D'$. This applies to $D.\mathrm{support}$ outside the cut.
* `countBelow` (`code/U1Bounds.lean:13–68`) works for any $K,E,B$ number fields with maps $K\to E$, $B\to E$, any counting model, subset $D'$, $E$-point and finite set $S$ of primes of $B$. **If every hit contracts to $S$**, the count is at most $\big(\sum_{v\in S}\log Nv\big)/d_B$. The product of the distinct hit primes divides the extension of $\prod_{v\in S}v$. Its norm is bounded by $(\prod_{v\in S}Nv)^{[E:B]}$, and the degree cancels. This works for $S=\varnothing$ too. Use $B=M$ for TARGET. Hit containment is the missing input.
* `discNonneg` proves $\delta_A\ge0$ for every number field. `costAtQuarter` (`code/U1Bounds.lean:70–86`) gives $B_{1/4}(E)\le B_{1/4}(M) B_{1/4}(K)$ **assuming both** $d_E\le d_Md_K$ and $\delta_E\le\delta_M+\delta_K$. Sites:149–153 displays the surviving discriminant premise after the degree proof.
* `absorb` (`code/U1Bounds.lean:107–117`) proves for real $a,l>0$, $\eta=1/(2al)$ and arbitrary real heights and errors that
  \[
  \tfrac{3}{2a}h_\lambda\le h_{KD}+A,\quad h_L\le l h_\lambda+B,\quad
  h_{KD}\le n+\eta h_L+T
  \quad\Longrightarrow\quad h_\lambda\le a(n+T+A+\eta B).
  \]
  Here $T=C B_{1/4}(E)$ or $\delta_E+C$. The coefficient left after subtraction is $1/a$. This proves precisely the algebra after the two height comparisons are supplied.

### 1.7 Evidence and verification boundary

**EXACT-COMPUTED** verification receipts, `exec: true`. The tag `[theorem | kernel_verified | instance]` applies only to replayed proof terms with their exact types. All Lean work ran in the fresh resumable stage `local-replay` on the already authorized AWS research worker. Subscription only, `$0 Bedrock`. No provisioning or termination. No local build, remote Git operation or cloud archive retrieval. The stage and the recovered `U1-evidence.tar.gz` are retained outside the repository. `SHA256SUMS` covers 3,008 regular files. The recovered archive, manifest and every listed member were checked. The bundle includes the dependency sources and object receipts, selected Mathlib sources, probe objects and the solution module object, excluding the external toolchain and dependency object cache.

* `evidence/pre.txt`, `inputs.json`, `capture.log`, `pins.json`, `src/lake-manifest.json` and `graph.json` bind Lean **4.34.1** (`5045d0056413266e57c625dcd7c365b10e377c52`), Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` and openai/math `0a7d702ba75db81ba09de7600adeefcd637588c1` (Lean tree `3c4f656aec8dc5163e2d477d5c5267c50b92ab56`). All 38 files in `pinned/mathlib.sha256` also matched the existing Mathlib source tar tagged with that revision. The local cross-check is retained alongside the bundle. The solution source SHA-256 is `a2548627b84627c7a50aabfb6aa967a998c7a74056f4a2a99e8b943277d5054b` and the main `.olean` is `ba17dca82411fde254f3bce6e8a7c19d48d083009483499d1152a8d09d6b7c2b`.
* `build.py`, `build-01.log` and `build/*.json` record the 1,218-module OAI dependency closure. 977 matched source and cached object receipts, 241 including the selected solution were compiled in the isolated stage. `verify.py` rechecked source pins and all recorded object parts. `verify-01.log` binds the successful attempts `ar2, app1, w2, link1, b4, pt2` to `code/U1*.lean` and `.olean`. See `try.sh` and `tries/<attempt>/{digest,build.log,build.exit}`. The six final modules compiled with `lean -j1 -DautoImplicit=false -DwarningAsError=true`, each with exit 0.
* `certify.sh` and each `checks/<group>/` retain `commands.log`, `input.sha256`, `Query.lean`, exact printed declarations and `#print axioms` in `axiom.log`, `*.checker.log`, `imports.txt`, `roots.txt`, `reachable.tsv`, `replay.log` and exit files. Each `leanchecker -v <module>` explicitly logged replay and exited 0. Separately `Replay.lean` loads private declaration data, walks used constants from all stored U1 declarations including generated ones and closes mutual inductives. It replays in `mkEmptyEnvironment 0` with **zero imports**, checks every name, level list and type, and compares each named theorem proof value. All three runs exited 0. All 37 axiom queries returned exactly `[propext, Classical.choice, Quot.sound]`. No custom axioms, unsafe or partial declarations, `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat` or `Lean.trustCompiler` were reachable.

| Group | Modules after `U1` | Named / stored | Empty-kernel declarations | SHA-256 of `replay.log` |
|---|---|---:|---:|---|
| core | Arithmetic, Applications, Witness, Linked | 28 / 32 | 142650 | `2be0fad517f337e3e2471ae044f9f7a9ba539bab5f66759dafafb18e57be9b85` |
| bounds | Bounds | 8 / 15 | 57986 | `62c3146a6da4d5213ebfc869ad02c386009e0d0c4a4648caa4000acd9a3626ff` |
| outside | Outside | 1 / 1 | 38508 | `f1c92fe4ab6531ecbaf270ec3f57d195fefebf95073437fd6904d94807caa623` |

The closures overlap. These counts describe coverage only. The core closure includes the actual UV theorem. `evidence/{Inspect,Extra,Sites}.lean` and their logs record `#print`, `#synth`, `#check` and expanded terms. They do not add theorem roots. The earlier `FrozenUV` and `SameName` comparison attempts encountered auxiliary-name differences. `code/Signatures.lean` supplied explicit arguments incorrectly. Those exploratory attempts remain for provenance. Only `OutlineCheck`, `Difference`, the successful inspection logs and the stated final modules support the findings.

**Boundary checks.** Sites:29–34 instantiates the rational identity point and $R=1$. At $R=0$ the ceiling is zero so UV's $1\le b$ fails, and no number field has $f\le0$. The self case uses the identity map explicitly. The finite-support and order proofs exclude reliance on the infinite-support default of `finsum` or on unconstrained choice. No inference is made for a point on the cut, a zero fibre vector, a nonreduced boundary presented only by its support, or an arbitrary proposed height function.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**CONDITIONAL [implication | unchecked | class]**, `exec: false`. The following inputs for TARGET remain outside the certified statements. Substituting $n(P)\le s+O(1)$ and the field bounds in `absorb` would give the two right-hand bounds in (D) off the excluded loci on a fixed stratum, respectively $a s+O(f^{1/4}(1+\delta_M))$ and $a(s+\delta_M)+O_R(1)$. Here the constants may also depend on the fixed geometry and chosen data. The table separates the comparisons still required.

| Interface | What remains to be established |
|---|---|
| $X,\pi,D$ and the log line | Supply the actual resolved stratum over $K$ with smooth, proper and integral instances. Identify its reduced inverse boundary as ideal data satisfying the stalk test or the two parts of `normalCrossings_iff`. Match the intended canonical and boundary factors to the represented lines. |
| $L=l\lambda$ and `Big` | Represent the extended integral multiple by an `IsLine` module. Identify the dimension and prove the section lower bound in `bigAlong`, or give the affine unit locus in `Geometry.Big`. The generic-finiteness assertion alone is no Lean term for either test. |
| Conventional heights | Identify the actual absolute heights up to uniform bounded error in `Weil`, with the stated normalization. Establish the section and tensor-height estimates in `absorb` off the section divisor. Existence of *some* Weil pair leaves those estimates open. |
| Geometry of hits, TARGET:132 | Produce the spread-out maps and prove the specific containment required by `countBelow` outside fixed exceptions and 3. In particular verify specialization of the principal polarization (G1), level extension and disjointness from the closure of the boundary. Control the normalized weight of the fixed exceptions uniformly. |
| Compositum discriminant, TARGET:134–137 | Supply $\delta_{M K}\le\delta_M+\delta_K$ for the actual compositum, including shared and wild primes. `chargeRat` reaches $\delta_E$. `costAtQuarter` consumes the further inequality. The local different argument in TARGET:137 is a separate mathematical comparison, unverified in this probe. |
| Downstream claims and review | U2 (toroidal, Satake and theta comparisons), G2–G4, the stratum induction and record finiteness are outside U1. In particular a changing $K$ changes the bounded-degree cap. A distinct lineage must still compare the exact statements, hypotheses, quantifiers, constants and applications to UV and TARGET. |

## 3. HUNCHES & UNEXPLORED BRIDGES

None.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

None. No mathematical refutation. The raw expression difference in the theorem-type comparison disappears under kernel definitional equality.

## 5. DO-NOT-REDO & KILL CRITERIA

* Reuse the pinned declarations and receipts while the inputs are unchanged. If a source, toolchain or object binding changes, revalidate the affected result before reuse.
* If only a support set or an unspecified height is given, withhold the corresponding NC or Weil identification. If hit containment is missing, stop at `countBelow`. If the compositum inequality is missing, retain $\delta_E$ and $B_{1/4}(E)$.
* If a proposed use chooses $Z$ after the point, lets $C$ depend on $E$, or uses the rational branch without a positive cap and a degree bound, reject that application. If distinct-lineage alignment is pending, keep the lane unchecked.

```yaml
completion_record:
  proved: >-
    [theorem | kernel_verified | universal] For all number fields F to E, charge F E ≤ δ_E, with zero for identity E to E. For every real u, cost u ℚ = 1.
    [implication | kernel_verified | class] Under the exact UV geometric hypotheses, both cuts at u = 1/4 hold for every lifted point off the respective cut, the rational branch requiring d_E ≤ ceil(R d_K) with R > 0. Least descent, the Weil pair and outside points have separate witnesses.
  open_assumptions: "Actual stratum, reduced boundary, Hodge line and section growth, conventional heights, hit containment and compositum discriminant comparison remain. No promotion of (D), (C), (5) or finiteness."
  hunches: "none"
  refuted: "none"
  do_not_redo: "Reuse the unchanged kernel receipts. If any comparison is absent, retain the corresponding explicit premise."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM — the two formal UV applications and non-vacuity tests isolate the exact remaining geometric and arithmetic comparisons."
  audit_needed: "Distinct-lineage Rule 11 specification alignment for UV, the linked cuts, witnesses, normalization and TARGET lines 130–135."
  next_attack: "Prove Hit containment for the spread-out marked moduli map at good primes and feed it to U1.countBelow."
  deliverables_sha256:
    evidence: "U1-evidence.tar.gz bb4d453ae2724b071793a9892717484f35338b0e6a1cab160ea381d110f4cf4e"
    manifest: "SHA256SUMS 37c9a48848d1c46dbe2c42c0b5c291678a0400fa2f3f01ff8c4ae6ffda1f28ea"
    arithmetic: "code/U1Arithmetic.lean 63008d989c08d0abc7ad88e68f07e444adfc372857ac74ba914c5ae1da024413"
    applications: "code/U1Applications.lean 1eedb7f8c7340db5851dbf700f7be55ff1fe5fbf24001e5c142a328fc6f5f221"
    linked: "code/U1Linked.lean ad4fa1920160607fcd594d95963dd1d2705b9b66264f321f986fe98d6ea8ad35"
    witnesses: "code/U1Witness.lean e1068c65000915fe4f1e02af0f099b64fe20709ad6b261380f16c0e292b539c2"
    bounds: "code/U1Bounds.lean 95891f751b3869ad225712583cda4d18ed1bb63115ebf9ec29f966170cd2eaec"
    outside: "code/U1Outside.lean f60882131160ae16539d5431f5bb27f2ca0b7d915416f82b9ee8732a70839052"
    replay: "Replay.lean 7f44622b9043c14e3e6627425317146bd665c102551c8cbb5f3140f52793e152"
    comparison: "frozen/OutlineCheck.log 84d275ade373a4492b18b679ab4840b973b3d0dedb9a03b31794025d0001edfa"
    inspect: "evidence/Inspect.log ab46fa89e2675c1226834e38669687601a72166b69aec30cbaf054e66027f2ee"
    extra: "evidence/Extra.log 9e8fc21b2be07608d6ff8fe721aa152edad8b0180ce0737109c4bca2e798c727"
    sites: "evidence/Sites.log 8a593f5bb1933127d6b6947854a71a475f5dd6fcb82e9abab1ac989f18b426be"
```
