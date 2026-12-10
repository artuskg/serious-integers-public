# Stage B · Gate B Lean audit 14 · Wave 8, part 1

**Mechanical Gate B passes for all four modules at `a1a5122a899d4527745fd451af3eee9ba7e4c837`.** The cumulative census is **54/54 tracked proof modules, 42,826 physical lines and 6,355 stored declarations**. This batch contributes 3,578 lines, 569 declarations and 515 kernel theorems. The previous 50 modules have identical Git blobs at the old and new pins. [Previous 50-module receipt](../../wiki/pages/08-lean-inventory.md#L152-L166)

| Slot | Archive result eligible for `[lean-direct]` | Mathematical boundary |
|---|---|---|
| W8-06 | Pure least special hulls and the three-clause pure Zilber–Pink reduction, certified mixed optimal finiteness, the Skolem equivalence, and the stated Tate, conductor and minimality results | The mixed certificate and the local nonsingularity alternative matter. The full E09-Joint implication remains open. |
| W8-01 | `IsMarkedDisc → IsDisc` for the literal archive types | `[lean-helper]` for the finite height model, normalized jets and rational point arithmetic. The constant-ratio control is false. Same-file negative witnesses are incomplete. |
| W8-04 | One singular model satisfies archive global minimality and refutes both proposed wild bounds with the discriminant premise omitted | `[lean-helper]` for the two numerical squarefree comparisons. The repaired nonsingular bounds and the global Tamagawa estimate require separate proofs. |
| W8-05 | Two conditional refutations of the literal `OffLines` statement at exponent seven | `[lean-helper]` for the polynomial rigidity and geometric-family obstructions. An exponent-seven height violation or an unbounded family remains to be exhibited. |

## Rebuild and source custody

The TAR contains 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All **41/41** Lean sources matched their unique regular TAR members, extracted workspace files and pinned Git blobs byte for byte before and after the audit. The candidate sources are later proof files. Each one matched its supplied digest, pinned Git blob and actual toolkit compiler input. The previous census pin is `99e3ca7308a82ab786e4bd2609a7e1bcee09ef26`. The four additions are the entire difference in the tracked proof-module inventory. During the audit the shared branch advanced to `13b322ea7ef3b41252ea579575a87c1ab7362c8a` with a separate research report and inbox entry. A final pin-to-workspace comparison verified all candidate and archive bytes again. The census and theorem verdicts refer to the requested pin. [Prior census](../wave-07/gateb_lean_audit_w7_batch2_astra.md#L38-L47)

| Candidate | Bytes | Lines | Source SHA-256, before and after |
|---|---:|---:|---|
| [W8-01](../lean_direct/Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean) | 13,774 | 450 | `fff15feafc80802bf83891ee0c53c0162c2e83281a5467ac52452b0b6db03e40` |
| [W8-04](../lean_direct/Wave8_E09_WildAndTamagawa_Obstructions.lean) | 2,974 | 90 | `4927507a9e4a951a8fd6fcdcc8f3bc1dc975b55833807e6be0903b6daef8ea86` |
| [W8-05](../lean_direct/Wave8_FermatSeptic_NodalSextic_And_FourTermN7.lean) | 26,148 | 798 | `ebb38e371a919a25972a7e7f429c2528d2e7a5b7e10051a92938679dfa6a8e6b` |
| [W8-06](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean) | 102,346 | 2,240 | `31a0cc75331cb05ee8a9d2b529fd043acbb55cdeb4e58e65e0919a6b3f30535a` |

**Archive import count.** The pinned headers contain **11 occurrences of nine distinct archive modules**. W8-04 and W8-06 share both `SzpiroConjectureSharp` and `AbcInequalityRationals`. Each file also imports `Mathlib`. The table exhausts the archive imports named in the brief and returned by Lean's header parser. Each was rebuilt from source in an initially empty private archive cache. All nine compiler copies and all nine source-hash stamps matched the TAR after the run. [W8-01 imports](../lean_direct/Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean#L1-L4) · [W8-04 imports](../lean_direct/Wave8_E09_WildAndTamagawa_Obstructions.lean#L1-L9) · [W8-05 imports](../lean_direct/Wave8_FermatSeptic_NodalSextic_And_FourTermN7.lean#L1-L5) · [W8-06 imports](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1-L6)

| Archive member | Slot | SHA-256, before and after |
|---|---|---|
| [AbcInequalityFields](../../statements_only/statements_only/AbcInequalityFields.lean) | W8-04 | `6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9` |
| [AbcInequalityRationals](../../statements_only/statements_only/AbcInequalityRationals.lean) | W8-04, W8-06 | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` |
| [FourTermEquation](../../statements_only/statements_only/FourTermEquation.lean) | W8-05 | `d3f2dd28ba65e089b505f5f7b7d706464e4b41dcfa8828cb2b170cd33820ca2e` |
| [SharpMordellConjecture](../../statements_only/statements_only/SharpMordellConjecture.lean) | W8-01 | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| [SkolemProblem](../../statements_only/statements_only/SkolemProblem.lean) | W8-06 | `5f819c7d08826e7ef3391ecaaf0547d56b1f05c4b093e170213f497bba86a19b` |
| [SzpiroConjecture](../../statements_only/statements_only/SzpiroConjecture.lean) | W8-04 | `5b263260bd27c4c5df723b5ad31f7bdfaf741e150e8454b59d168a8b76e0c77d` |
| [SzpiroConjectureSharp](../../statements_only/statements_only/SzpiroConjectureSharp.lean) | W8-04, W8-06 | `b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9` |
| [ZilberPinkConjecture](../../statements_only/statements_only/ZilberPinkConjecture.lean) | W8-06 | `5f195ecbe9696f46b7e5f3d3a29296116d61c6ecaa4e0591ff724a464e274749` |
| [ZilberPinkHeights](../../statements_only/statements_only/ZilberPinkHeights.lean) | W8-06 | `0afd981ec05554a46e72ee968bbe6fb37c12c1820c3668d79bf3634ffbb1bf66` |

The compiler reported Lean `4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52`. The Mathlib source checkout and its build dependency record identified `d13f23b723b8a846827a245b89c10fc7d3f11612`, the `v4.34.1` toolchain bump. The pinned toolkit had SHA-256 `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9`. Its search path used the eight official dependency packages, the fresh archive objects and the candidate's own output directory. *Toolchain paths and package filter* *(private archive)*

| Slot | Source theorems, public + private | Stored theorems | All stored declarations | Compile / replay / axiom exits | Errors / warnings | Bad axioms / placeholder hits | Positive controls |
|---|---:|---:|---:|---|---|---|---:|
| W8-01 | 28 + 3 | 55 | 77 | 0 / 0 / 0 | 0 / 0 | 0 / 0 | 1/1 |
| W8-04 | 8 + 0 | 8 | 10 | 0 / 0 / 0 | 0 / 0 | 0 / 0 | 4/4 |
| W8-05 | 47 + 2 | 84 | 95 | 0 / 0 / 0 | 0 / 0 | 0 / 0 | 1/1 |
| W8-06 | 83 + 75 | 368 | 387 | 0 / 0 / 0 | 0 / 0 | 0 / 0 | 5/5 |
| **Total** | **166 + 80** | **515** | **569** | **all 0** | **0 / 0** | **0 / 0** | **11/11** |

All 166 public theorems have matching in-source `#print axioms` commands. The 515 kernel theorems comprise 166 public source theorems, 80 private source theorems and 269 generated theorems. The other 54 stored declarations have non-theorem kinds. All four candidates set `maxHeartbeats` to **1,600,000** wherever they set it. The toolkit applied a 240-second timeout to each candidate phase. Its metaprogram for traversing the environment has its own unbounded heartbeat setting and ran under that wall-clock timeout. Candidate warning counts apply to the unchanged candidates. The original archive deliberately admits its lowercase `statement` endpoints. *Scanner implementation* *(private archive)* · *Compiler, replay and audit* *(private archive)*

For every stored name, the scanner checked the serialized constant table, kernel lookup and owning module before calling `Lean.collectAxioms`. Its traversal from all 569 roots followed referenced constants in types and bodies. **Zero** roots used `sorryAx` or any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The closure reached **zero** imported archive placeholders. A separate inspection of every serialized declaration found zero unsafe, partial or axiom declarations. A separate `#print axioms` run agreed name by name for **569/569** roots and detected `sorryAx` in **9/9** distinct archive endpoints. Per candidate the detection rate was **11/11**. As a sensitivity test, a separate two-theorem module passed a genuine archive placeholder through a private intermediary. It compiled and replayed. The toolkit then rejected it, flagged `sorryAx` in both theorems and identified `SkolemProblem.statement` in the dependency closure. *Control and dependency checks* *(private archive)*

| Slot | Compile / replay / axiom seconds | Replayed candidate object SHA-256 |
|---|---|---|
| W8-01 | 4.788 / 4.506 / 5.309 | `e1fbab91d892fb1575c48521232477139d198c099a283045591805711113771c` |
| W8-04 | 4.145 / 4.632 / 5.348 | `72fa95a4873baa8c33748f675d79ce93c62cf1f4e7408d7f2a3cc3a8890cb6dc` |
| W8-05 | 6.397 / 4.885 / 6.745 | `cabe0a9a40208055574f9975f6a47e06c6edfe710e9c95b795c40d684795a1cf` |
| W8-06 | 6.402 / 4.885 / 5.158 | `d7bba3ef5d43cea7146e25239376174d3849f655a27bd23b52408e140c959bf6` |

## W8-06 · Zilber–Pink

**`[lean-direct]` Pure least special hull.** `pure_modelHeights_least_special_hull` takes precisely `ZilberPinkHeights.PureShimuraBounds.ModelHeights`, an arbitrary pure conjecture lattice `L` of rank `n`, `J ∈ periodPoints L`, and arithmetic `Γ` (with `J` and `Γ` as data). For **every** `Subvariety L J Γ W` it produces `∃ S, IsLeast {T | Special L J Γ T ∧ W ⊆ T} S`. Least is with respect to inclusion. The translation retains the structure constants, alternation and Jacobi fields of the original lattice. The proof compares the two archives' forms, closed sets, chains, dimensions, defects and optimality. It derives a sufficient size from arithmeticity, uses level 3 and chooses `e = 1`. `ModelBound` supplies the cutout for every closed `V`, and `FewOptimal` already contains a least special hull for every optimal `W`. Taking `V = W` works because a subvariety is optimal in itself. [Cross-archive translation](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L29-L108) · [Hull proof](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L110-L146) · [FewOptimal](../../statements_only/statements_only/ZilberPinkHeights.lean#L240-L255) · [ModelBound and ModelHeights](../../statements_only/statements_only/ZilberPinkHeights.lean#L290-L312)

**`[lean-direct]` Three-clause pure reduction.** The public signature starts with `ZilberPinkHeights.Statement`, followed by these three universally quantified pure conjecture clauses. Each ranges over `n,L,J,Γ` under the same period-point and arithmetic-group hypotheses.

1. Every point of the Hermitian domain has an arithmetic orbit that is a subvariety.
2. Every special set is a subvariety.
3. `complexDimension L J` is the greatest element of the domain's chain lengths.

The result is exactly `ZilberPinkConjecture.PureShimura.ZilberPink`. It yields all four `WellDefined` clauses, optimal finiteness for every subvariety, and **`AtypFinite`**. The last clause supplies a finite family of atypical subvarieties covering every atypical subvariety by inclusion. The proof constructs this family from optimal atypicals using a minimum-defect, maximum-dimension extension. The public theorem takes the full heights `Statement`. Its proof uses the `ModelHeights` conjunct. There is no assumed hull, assumed atypical finiteness or proxy record. An independent archive test accepts the zero vector as a period point of the rank-zero abelian lattice and rejects it for the rank-one abelian lattice. This tests the period-point guard on concrete data. The target archive's full `Statement` also has mixed and effective-bound conjuncts. [Literal pure definition](../../statements_only/statements_only/ZilberPinkConjecture.lean#L85-L106) · [Optimal extension and cover](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L272-L336) · [Exact export](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L341-L361) · [Both full statements](../../statements_only/statements_only/ZilberPinkHeights.lean#L392-L395) · [Conjecture conjunction](../../statements_only/statements_only/ZilberPinkConjecture.lean#L305-L313)

**`[lean-direct]` Mixed certified finiteness.** From `MixedShimuraBounds.Models.Heights`, for `n,D,μ,N,s` with `μ ∈ periodPoints D`, `Small D s` and `0 < N ≤ s`, the theorem chooses **one** subgroup `Λ`, finite index type `κ` and coordinate map `θ`. Its outputs include `Index D μ Λ (ack 26 (s+1))` and entrywise divisibility of `γ−1` by `N` for `γ ∈ Λ`. For every arithmetic `Γ` **containing** `Λ` and every `V,b` with conjecture-side closedness **and a heights-side `CutOutOverIntegers` certificate in those coordinates**, the set of conjecture-side `OptimalWithin D μ Γ V` is finite with `ncard ≤ ack 26 (b+s+1)`. The two archived mixed data agree field by field. The model's general closedness clause gives complex equations, whereas the cutout requires bounded integer polynomials and a bounded algebraic parameter. Arbitrary arithmetic subgroups, arbitrary complex subvarieties and mixed least hulls remain outside this export. [Mixed export](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L450-L480) · [Model and integer cutout](../../statements_only/statements_only/ZilberPinkHeights.lean#L356-L374) · [Quantifiers of Heights](../../statements_only/statements_only/ZilberPinkHeights.lean#L380-L388) · [Mixed conjecture](../../statements_only/statements_only/ZilberPinkConjecture.lean#L237-L243)

## W8-06 · Skolem

**`[lean-direct]` The exact equivalence is `SkolemProblem.Statement ↔ skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit`.** The seven archived conjuncts are zero existence decision, a computable zero-set descriptor, the specified zero bound, computability of that bound, positivity decision on simple lists, explicit periodicity, and explicit positivity. `skolem_computable_unconditional` proves `Computable₂ skolemExplicit` with no conjectural premise via the stronger `Primrec₂` result. Periodicity alone constructs the descriptor and the zero decision. Explicit positivity gives the Boolean positivity test. The retained zero-bound clause is used for the stated bound itself. The theorem proves equivalence and leaves the logical independence of the three retained clauses undecided. [Seven archive conjuncts](../../statements_only/statements_only/SkolemProblem.lean#L164-L181) · [Primitive recursion](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L934-L1004) · [Descriptor and decision](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1224-L1259) · [Final equivalence](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1276-L1314)

| Archive use | Input and coefficient convention | Domain of the conclusion |
|---|---|---|
| Zero set and zero decision | `recSeqList c init` has order `c.length`. Its last update is `Σ i, c[i] * state[Fin.rev i]`. Initial coordinates use `init.getD i 0`, padding or truncating to that order. | Every pair of integer lists. At order zero the output is identically zero for every initial list. |
| Positivity decision | `listRecurrence a init` shifts `init` and appends its forward dot product with `a`. `IsLinearRecurrence` uses `u(m+k) = Σ i, a[i]u(m+i)`. | `IsSimpleList` requires equal lengths, separability of `X^k−Σ a[i]X^i` over the rationals, and a nonzero constant coefficient. The Boolean program is total and its correctness is promised on this domain. |

The implementation uses **two different primitive-recursive evaluators**. Its zero-set code explicitly reverses the state in the dot product. Its positivity code proves the forward recurrence under the equal-length condition and uses the sum of absolute input entries as a common height bound. The empty pair is simple because its characteristic polynomial is 1. Its forward state steps from `[]` to `[0]`, and its sequence is zero at every index. [Archive evaluators](../../statements_only/statements_only/SkolemProblem.lean#L20-L37) · [Simple recurrence](../../statements_only/statements_only/SkolemProblem.lean#L47-L55) · [Forward lists and simplicity](../../statements_only/statements_only/SkolemProblem.lean#L142-L158) · [Reverse evaluator](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L665-L758) · [Empty and forward cases](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L799-L858) · [Height bound and simplicity](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L860-L903)

**Adversarial Lean tests.** For `a = [2,−1]` and `init = [1,2]`, the characteristic polynomial is `X²+X−2`, separable with constant term −2. The forward sequence has value **0** at index 2. The reverse evaluator equals **`k+1` at every index**, so it takes value **3** at index 2 and never vanishes. With `([], [7])`, the forward value at index zero is 7 and the reverse value is 0. The unequal lengths exclude that pair from the positivity guarantee. With coefficients `[2,−1]`, reverse evaluation at index 2 gives −7 on `[7]` and −1 on `[7,3,99]`. These checks exercise reversal, zero padding and ignored excess data. [Archive recurrence order](../../statements_only/statements_only/SkolemProblem.lean#L20-L33) · [Archive positivity domain](../../statements_only/statements_only/SkolemProblem.lean#L142-L158)

**Descriptor endpoints.** With `B = skolemExplicit N H` and positive `L = skolemPeriod N`, exceptional zeros run through `0 ≤ j ≤ B`. The starts of the progressions run through `B < j ≤ B+L`, each stored as `(j,L)`. Membership requires **both** `j ≤ k` and `k % L = j % L`. A generic archive descriptor may contain period zero. Natural-number remainder modulo zero is the original dividend, so such an entry denotes its singleton start and causes no false positive in the nonempty-list existence test. The constructed descriptors use positive periods, including `skolemPeriod 0 = 24`. A scratch test with `B=2,L=3` returned exceptional list `[1]` and progression list `[(5,3)]` for zeros at 1 and the tail `5,8,11,…`. Index 2 shares that residue and is correctly excluded. The bound obtained from periodicity alone for zero existence is `B+L`. Positivity instead tests through `signsExplicit k H` inclusively using the forward evaluator. [Archive threshold and descriptor](../../statements_only/statements_only/SkolemProblem.lean#L33-L37) · [Strict periodicity](../../statements_only/statements_only/SkolemProblem.lean#L69-L86) · [Zero-period-safe decision](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1025-L1068) · [Exceptional zeros and progressions](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1102-L1152) · [Computable Boolean test](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1276-L1304)

## W8-06 · Tate forms, conductor and minimality

**`[lean-direct]` Local Tate bounds.** Fix any prime `p`, `E : WeierstrassCurve ℚ_[p]`, `W : WeierstrassCurve ℤ_[p]` and archive Kodaira symbol `κ`. With `IsModelOf W E` and `IsTateForm W κ`, the following are the exact conclusions, with `c = κ.componentCount` and `v = W.Δ.valuation`. [Archive symbol and component counts](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L136-L154) · [Tate forms, models and Ogg values](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L176-L201)

- `conductorExponent_add_component_le_of_nonsingular` also takes `W.Δ ≠ 0` and gives `conductorExponent E + c ≤ v+1` for every symbol. The divisibility proof covers every archive pattern, including the two branches of `I*`. Nonsingularity converts divisibility to a valuation bound, so `v+1−c` is a feasible natural-number Ogg witness. `Nat.sInf_le` then gives the result. The companion theorem with `[E.IsElliptic]` obtains nonsingularity from the model. [Feasible witness](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1349-L1364) · [Case analysis](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1471-L1521) · [Nonsingular and elliptic bounds](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1614-L1643)
- `conductorExponent_add_component_le_iff_nonsingular_or_one_component` needs just the model and Tate-form hypotheses and gives **`(conductorExponent E + c ≤ v+1) ↔ (W.Δ ≠ 0 ∨ c = 1)`**. Here `PadicInt.valuation 0 = 0` even though every prime power divides zero. For the unqualified all-symbol inequality, the remaining issue is whether the terminal archive Tate tests can hold with `Δ=0` and `c≥2`. The equivalence alone supplies neither such a model nor its exclusion. [Exact equivalence](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1862-L1882)
- Good reduction yields local exponent 0. Exact positive discriminant order `n` and unit `c₄` yield local exponent 1. The lower bound excludes a zero Ogg witness using *all* integral models and the fourth- and twelfth-power change laws for `c₄` and `Δ`. The number-field `minDiscOrd` and the separately defined `condExp` have their own model and minimality conditions. The exported `condExp ≤ 2` is for that archive's piecewise tame definition. [Multiplicative model argument](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1554-L1611) · [Good and multiplicative results](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1662-L1736) · [Number-field definitions](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L47-L70) · [Number-field exports](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1744-L1777)

**`[lean-direct]` Global conductor.** `conductor_eq_radical_of_multiplicative_bad_primes` takes integral `W`, `W.Δ ≠ 0` and, for **every** prime divisor of `|W.Δ|`, the condition `p ∤ |W.c₄|`. It concludes exactly `conductor (W.baseChange ℚ) = AbcInequalityRationals.AbcStatement.naturalRadical W.Δ.natAbs`. Global minimality is absent from the signature. The proof derives finite support, zero exponents off the discriminant and exponent one at every indicated bad prime. For arbitrary nonsingular `W`, the archive radical of the conductor divides the archive radical of the discriminant. [Finite support and finite product](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1920-L1955) · [Local exponent one](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1992-L2025) · [Radical theorems](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L2041-L2078) · [Literal naturalRadical](../../statements_only/statements_only/AbcInequalityRationals.lean#L13-L17)

**`[lean-direct]` Global minimality and `11a1`.** `globallyMinimal_of_twelfth_power_free` takes integral `W`, `Δ≠0` and `∀ p : ℕ, p.Prime → ¬ p^12 ∣ |Δ|`. Its conclusion quantifies over every rational variable change and every integral model in the resulting isomorphism class, as in the unmodified `IsGloballyMinimal`. For `q=u⁻¹`, the denominator of `q` to the twelfth power divides `|Δ|`, hence `q` is a nonzero integer and the transformed absolute discriminant cannot decrease. For `⟨0,−1,1,−10,−20⟩`, Lean proves `Δ=−11^5` and `c₄=496`. At 11 the model is `I₅`, fails `I₀` and has local exponent 1. At 2, 3, 5 and 7 the exponent is 0. The unconditional exports are `elevenA1_conductor : conductor (elevenA1.baseChange ℚ) = 11` and `elevenA1_isGloballyMinimal : IsGloballyMinimal elevenA1`. [Archive minimality](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L37-L41) · [Explicit curve and local controls](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1782-L1852) · [Conductor 11](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L2080-L2094) · [Minimality proof and instance](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L2106-L2151)

A separate Lean counterexample tests the omitted hypotheses. The curves `y²=x³−81x` and `y²=x³−x` are related over the rationals by scale `u=3`. Their discriminants are `64·3^12` and `64`. Thus the larger equation fails the archive global-minimality test. The smaller equation gives a good integral model at 3, so the archive conductor of the larger equation has exponent zero at 3. Its discriminant radical is 6. This disproves unconditional radical equality for arbitrary nonsingular integral equations and shows why twelfth-power freeness is substantive in the sufficient minimality criterion. [Archive change-of-model predicate](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L37-L41) · [Good-prime exponent](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1670-L1682) · [Prime divisibility criterion](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1968-L1985)

## W8-01 · Two-prime heights, jets and the marked disc

**`[lean-helper]` Finite height model.** The model works with `S={2,3}` and one global rational multiplier `H=2^m₂3^m₃`. Write `A(a)=a₂ log 2+a₃ log 3` and `G(a)=2A(a)`. `HeightLe a₂ a₃ b` quantifies over the two integral multiplier exponents and real `α,h₂,h₃`. It imposes `A(m)≤α`, `hᵢ≥max(0,−mᵢ−aᵢ)` and `α+Σhᵢ log pᵢ≤b`. In particular `α` may be negative. `height_iff` gives exactly `−A(a)≤b`, with minimum attained at `m=−a` and both finite costs zero. For the constant rational ratio 4, `a=(2,0)` and `H=1/4` give `b=−2 log 2<0`. This is the witness in `requested_constant_control_is_false`. For `a=(2,2)` the same global `H=1/36` works at both places. Scratch Lean rejects a bound one unit below the first minimum. The finite model supplies neither a global adelic lattice nor an identification with archive `MarkedHeightLe`. [Definition and exact minimum](../lean_direct/Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean#L28-L91) · [Constant and varying controls](../lean_direct/Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean#L93-L125) · [Archive marked height](../../statements_only/statements_only/SharpMordellConjecture.lean#L154-L163)

`intrinsic_comparison` assumes `kᵢ+tᵢ≥0` at both primes and `HeightLe(2(b−t),z)`. It yields `G(k+t)≤G(k+b)+z` and `0≤G(k+b)+z`. Choosing `k=(−1,0)`, `b=t=(0,0)` and `z=0` makes the last inequality false after the first integrality hypothesis is dropped. The file's concrete lifts multiply by 6, 3 and 2, and its scalar equality witness attains zero. It does not construct a higher-rank intrinsic lattice or give the global lower covolume estimate. [Comparison, lifts and equality](../lean_direct/Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean#L149-L216)

**`[lean-helper]` Normalized formal jets and the rational point.** `complete_jet_determinant` quantifies over every `N : ℕ` and `U : PowerSeries ℚ` with constant coefficient 1. For `T=XU` the matrix has entries `i! [X^i] T^j`. It is lower triangular with diagonal `i!`, including the empty product 1 when `N=0`. Dropping normalization allows `U=0,N=2` and determinant zero. The inert and split radii and gains in this file are evaluations of rational expressions at the listed primes. No elliptic formal-group radius or identification with a complete elliptic jet lattice is proved by those evaluations. [Radii and gains](../lean_direct/Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean#L220-L247) · [Matrix and determinant](../lean_direct/Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean#L249-L277)

`point12_onCurve` proves `y²=x³−2x` for the explicit rational pair `point12`. The file proves three affine doublings of `(−1,1)`, a nonvertical addition of the fourth and eighth multiples, and the integer equation for the numerators. Independent exact rational addition of the base point eleven times recovered the same coordinates in lowest terms. The common denominator parameter is `d₁₂=2316186053639990532`, with `v₂(d₁₂)=v₃(d₁₂)=2` and `v₇(d₁₂)=v₁₁(d₁₂)=1`. The stored theorem type is a coordinate equation. The missing elliptic Laurent-series algebra, marked genus-one disc instance for this point, and dyadic radius are separate mathematical obligations. [Affine formulas and point coordinates](../lean_direct/Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean#L283-L320) · [Arithmetic, factorization and exact divisibilities](../lean_direct/Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean#L321-L383)

**`[lean-direct]` `markedDisc_isDisc`.** For the original fields, algebra, subalgebra `A⊆F((X))`, marks `χ`, absolute value `v`, map `ι` and scale `μ`, this proves `IsMarkedDisc g χ v ι μ → IsDisc g v ι μ` for arbitrary genus and number of marks. It keeps the nonzero scale, order/leading-coefficient law and normalized witnesses for each `2g≤k≤4g`. The recorded finite linear combination puts each witness in `span E (range ι)`. The result forgets the marked evaluation bound. [Original IsDisc](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L50) · [Original IsMarkedDisc](../../statements_only/statements_only/SharpMordellConjecture.lean#L142-L147) · [Forgetful proof](../lean_direct/Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean#L389-L417)

**Same-file witness finding.** The three new predicates are `HeightLe`, `OnCurve` and `ExactExponent`. `HeightLe` has explicit nontrivial satisfiers, an exact cutoff and a counterexample to constant-ratio nonnegativity. For `OnCurve` the file gives positive points but no theorem exhibiting a rejected point. For `ExactExponent` the conjunctions encode both divisibility and failure at the next power for positive examples. The file supplies no separate rejected tuple. Scratch Lean verified `¬OnCurve (1,0)` and rejected exponents 1 and 3 for `p=3,d=d₁₂`. Those external probes do not supply the checklist's same-file companions. Full four-layer sign-off for the W8-01 custom-predicate bundle is therefore **withheld**. The forgetful theorem uses only the archive disc predicates. [Witness rule](../../tools/spec_integrity_checklist.md#L11-L16) · [Curve predicate and examples](../lean_direct/Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean#L318-L355) · [ExactExponent](../lean_direct/Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean#L368-L383)

## W8-04 · A singular globally minimal obstruction

**`[lean-direct]` A counterexample to both locked wild bounds.** For `W=⟨0,0,0,−3888,93312⟩`, the cubic equals `(x−36)²(x+72)`. Here `Δ=0`, `c₄=186624`, `c₆=−80621568` and `g=gcd(|c₄|³,|c₆|²)=6499837226778624=2²⁴·3¹⁸`. The archive defines global minimality by `|Δ(W)|≤|Δ(W′)|` for each integral, rationally equivalent equation. For every singular `W` this follows from `0≤|Δ(W′)|`. Thus `singularWitness_globallyMinimal` really has the archive type. `no_uniform_two_bound_without_disc` negates the universal nondivisibility by `2²²` and `no_uniform_three_bound_without_disc` negates the one by `3¹⁷` under global minimality and **both** nonzero invariant hypotheses. Both fail on this one model. The archive's `OverRationals` separately requires `Δ≠0`. The counterexample concerns the earlier prompt with that premise omitted. [Pinned obstruction](../lean_direct/Wave8_E09_WildAndTamagawa_Obstructions.lean#L21-L71) · [Archive minimality and nonsingularity](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L239-L247) · [Original target](web_ui_prompts/prompt_w8_04_6pro_direct_r10_szpiro_sharp_and_bochner_area_lean.md#L125-L132) · [Repaired target](web_ui_prompts/prompt_w8_04r_6pro_direct_e09_area_tamagawa_and_wild_bounds_lean.md#L5-L17)

Independent Lean checks extend the witness to `y²=x³−3t²x+2t³`. Its discriminant is zero, `c₄=144t²`, and `c₆=−1728t³`. For nonzero integers `t` both absolute invariant powers equal `144³|t|⁶`, so the valuations grow without bound as `t` runs through powers of either prime. Setting `t=36` recovers the committed curve. The quantified family is audit evidence. The committed file contains the single explicit obstruction. [Pinned witness and invariants](../lean_direct/Wave8_E09_WildAndTamagawa_Obstructions.lean#L21-L53)

**`[lean-helper]` Squarefree controls.** `squarefree_k1_extremum_lt_constant` has the rational type `(4/2)(4/3)<4`. Its left side equals 8/3. `squarefree_k2_squared_extremum_lt_constant` proves the natural-number inequality `4¹²=16777216 < 256²·30030=1968046080`. For a squarefree discriminant and local factors at most 4 on its support and 1 elsewhere, the only factors `4/p>1` occur at 2,3. For the squared `k=2` bound the only factors `16/p>1` occur at 2,3,5,7,11,13. That extremum argument explains the two scalar checks. Neither Lean theorem quantifies over primes, discriminants or Tamagawa factors. This module proves no R10 implication, Bochner integrability theorem or global Tamagawa divisor bound. [Exact scalar exports](../lean_direct/Wave8_E09_WildAndTamagawa_Obstructions.lean#L73-L87) · [Requested negative control](web_ui_prompts/prompt_w8_04_6pro_direct_r10_szpiro_sharp_and_bochner_area_lean.md#L118-L121)

## W8-05 · Wronskians and the exponent-seven archive interface

**`[lean-helper]` Septic factor and sextic rigidity.** Over any commutative ring, `seventh_power_factor` proves `W(f⁷,g⁷,h⁷)=49(fgh)⁵ T(f,g,h)` for ordinary formal derivatives of univariate polynomials. For `sextic_rigidity` and `sextic_reduced_rigidity` the base is a characteristic-zero field. All four polynomials have **exact degree six**, their seventh powers sum to zero, `IsCoprime (abc) d` holds, and `W(a⁷,b⁷,c⁷)≠0`. Product divisibility and the degree bound force `deg W=deg(abcd)⁵=120` and `W=C(z)(abcd)⁵` for a nonzero scalar. Cancelling the common factor and 49 gives `T(a,b,c)=C(z′)d⁵` for a nonzero scalar and `deg T=30`. The committed positive control `T(X,X−1,X−2)=12` has degree-one inputs. The cancellation family `(a,−a,b,−b)` gives `W=0`. Neither supplies a degree-six off-line solution of the full antecedent. An independent symbolic check obtains `W(X⁴⁰,X⁴¹,X⁴²)=2X¹²⁰`, attaining the general degree bound. [Wronskian and factor](../lean_direct/Wave8_FermatSeptic_NodalSextic_And_FourTermN7.lean#L21-L48) · [Divisibility](../lean_direct/Wave8_FermatSeptic_NodalSextic_And_FourTermN7.lean#L75-L102) · [Degree bound](../lean_direct/Wave8_FermatSeptic_NodalSextic_And_FourTermN7.lean#L195-L233) · [Rigidity and controls](../lean_direct/Wave8_FermatSeptic_NodalSextic_And_FourTermN7.lean#L261-L371)

**`[lean-helper]` Two family obstructions.** `s4_homogeneous_obstruction` says the displayed homogeneous septic and `b⁴(5a³+9ab²+2b³)` have only `a=b=0` in any characteristic-zero field. The proof handles `b=0` first. On the chart `t=a/b`, the resultant of the septic and cubic, in that order, independently evaluates to `−42902159884288`. This rules out that coefficient family. `octic_quartic_no_diagonal_septic` assumes a characteristic-zero field with elements `i²=−1` and `r²=−2`, and vanishing of a diagonal septic on **every** point of **both** displayed quadrics `B²−C²=2XZ` and `BC=X²−2Z²`. The four evaluation points `(1,1,±1,0)`, `(1,−1,i,0)` and `(r,r,0,1)` give a seventh-power evaluation matrix of determinant −4. Thus all four diagonal coefficients vanish. General nonplanar rational sextics and elliptic quintics or sextics are outside these conclusions. [Two-quadric obstruction](../lean_direct/Wave8_FermatSeptic_NodalSextic_And_FourTermN7.lean#L434-L469) · [Homogeneous obstruction and its chart](../lean_direct/Wave8_FermatSeptic_NodalSextic_And_FourTermN7.lean#L637-L687) · [Separate genus inputs](../lean_direct/Wave8_FermatSeptic_NodalSextic_And_FourTermN7.lean#L471-L489)

**`[lean-direct]` Exact binding to `FourTermEquation.Arithmetic.PlaneOctic.OffLines`.** `Statement` unfolds to `Bound` and definitionally to `OffLines`. It quantifies over number fields and `N≥7` with **`N≠8`**, all four coefficients nonzero, a zero four-term sum and noncancelling pairs for every two distinct indices. Its conclusion is `HeightLe 29 N c x`. At `N=7`, `literal_septic_counterexample_refutes` additionally requires the *failure* of exactly that height predicate. `literal_unbounded_septic_family_refutes` fixes one field and one coefficient tuple and requires an everywhere admissible family with `∀ B : ℝ, ∃ n, B < logHeight (x n)`. The archive's right-hand side is then constant. Applying the archive inequality to a point above that constant divided by seven yields the contradiction. The single-point result is specialization and contraposition. Neither export constructs its counterexample premise. [Archive count and OffLines](../../statements_only/statements_only/FourTermEquation.lean#L10-L35) · [Both literal refutations](../lean_direct/Wave8_FermatSeptic_NodalSextic_And_FourTermN7.lean#L705-L748)

The pinned octic example uses `c=(1,1,−2,−32)` and `x=(1,1,1,0)`. Its stored proofs check the equation and the off-line pair conditions at the **excluded** exponent 8. Scratch Lean also verifies all the algebraic hypotheses at the allowed exponent 7 on this very point. Its tuple log height is zero and it **satisfies** the exact archive `HeightLe 29 7 c x`. This gives a concrete permitted input without a height violation. The archive requires the coefficients to be nonzero and permits a zero coordinate. [Octic controls](../lean_direct/Wave8_FermatSeptic_NodalSextic_And_FourTermN7.lean#L575-L606) · [Archive hypotheses and bound](../../statements_only/statements_only/FourTermEquation.lean#L22-L27)

## Specification checks and verification receipt

Twenty independently stated archive-facing types compiled against archive imports alone. Full-transparency comparison of those expected propositions with the stored theorem types matched **20/20**. Twelve additional explicit type ascriptions covering W8-01, W8-04 and W8-05 matched **12/12**. Seven deliberately altered types were rejected **7/7**: omitting `AtypFinite`, adding a pure premise, dropping the pure dimension clause, dropping the explicit Skolem zero bound, dropping Tate nonsingularity from its one-way bound, and dropping either subgroup containment or the integer cutout from the mixed theorem. These are type-discrimination controls. The mathematical force of premises was tested separately with the concrete examples above. [Type and witness criteria](../../tools/spec_integrity_checklist.md#L11-L16) · [Gate B criteria](../../tools/spec_integrity_checklist.md#L32-L44)

The W8-04, W8-05 and W8-06 candidates introduce arithmetic objects, polynomial operations and translations between existing archive data. They introduce no new `structure` or named `Prop`-valued `def`. W8-01 has the three local predicates audited above. The pinned Wave 8 targets are prose specifications. The four candidates are the only indexed Wave 8 Lean files, and this audit relied on the original archive interfaces and concrete mathematical objects. The scoped direct tags apply to the corresponding theorem types. Compiler coverage, same-file witnesses, completion of a mathematical program, and independent reviewer sign-offs are separate claims. This report records the Gate B work performed here. [Protocol](../../wiki/PROTOCOL.md#L59-L63)

The toolkit run can be reproduced from the repository root with a fresh external build directory in `AUDIT_BUILD` and one of the four module names from the source table in `MODULE`.

```sh
python3 tools/lean_4341_toolkit.py --work-dir "$AUDIT_BUILD/archive" compile \
  "attacks/lean_direct/$MODULE.lean" --out-dir "$AUDIT_BUILD/$MODULE" --timeout 240
```

A minimal recurrence-order regression check imports the unchanged W8-06 module and uses only the archive evaluators.

```lean
import DirectArrow_W8_ZP_Skolem_And_E09Conductor
open SkolemProblem.Arithmetic.Roth.Subspace
example : listRecurrence [2,-1] [1,2] 2 = 0 ∧ recSeqList [2,-1] [1,2] 2 = 3 := by decide
example (a : List ℤ) (k : ℕ) : recSeqList [] a k = 0 := by simp [recSeqList, recSeq]
```

<details>
<summary>Compiled Lean witnesses for the simple-list mismatch and the conductor counterexample</summary>

```lean
import DirectArrow_W8_ZP_Skolem_And_E09Conductor
set_option maxHeartbeats 1600000
open SkolemProblem.Arithmetic.Roth.Subspace DirectArrowW8Skolem Polynomial
namespace Audit14Order
theorem asymmetricSimple : IsSimpleList [2,-1] [1,2] := by
  have he : recurrenceCharPoly (fun i : Fin 2 => ([2,-1] : List ℤ).get i) = (X^2 + X - 2 : ℚ[X]) := by
    norm_num [recurrenceCharPoly, Fin.sum_univ_succ]
    <;> ring
  refine ⟨rfl, ?_, ?_⟩
  · change (recurrenceCharPoly (fun i : Fin 2 => ([2,-1] : List ℤ).get i)).Separable
    rw [he, separable_def']
    refine ⟨C (1/9 : ℚ)*(-4), C (1/9 : ℚ)*(2*X+1), ?_⟩
    have hD : derivative (X^2+X-2 : ℚ[X]) = 2*X+1 := by norm_num [derivative_sub, derivative_add, derivative_pow] <;> exact map_ofNat C 2
    rw [hD]
    calc
      _ = C (1/9 : ℚ) * 9 := by ring
      _ = C ((1/9 : ℚ)*9) := by rw [map_mul]; norm_num <;> exact (map_ofNat C 9).symm
      _ = 1 := by norm_num
  · change (recurrenceCharPoly (fun i : Fin 2 => ([2,-1] : List ℤ).get i)).coeff 0 ≠ 0
    rw [he]
    norm_num [coeff_sub, coeff_add]
theorem orderMismatch : listRecurrence [2,-1] [1,2] 2 = 0 ∧ recSeqList [2,-1] [1,2] 2 = 3 := by decide

theorem reverseAlways (k : ℕ) : recSeqList [2,-1] [1,2] k = (k : ℤ) + 1 := by
  let c : Fin 2 → ℤ := ![2,-1]
  let v : Fin 2 → ℤ := ![1,2]
  have hi (m : ℕ) : (recStep 2 c)^[m] v = ![(m : ℤ)+1,(m : ℤ)+2] := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      funext i
      fin_cases i <;> norm_num [recStep, c, Fin.sum_univ_succ, Fin.rev] <;> ring
  have hc : (fun i : Fin 2 => ([2,-1] : List ℤ).get i) = c := by funext i; fin_cases i <;> rfl
  have hv : (fun i : Fin 2 => ([1,2] : List ℤ).getD i 0) = v := by funext i; fin_cases i <;> rfl
  change recSeq 2 (fun i : Fin 2 => ([2,-1] : List ℤ).get i) (fun i : Fin 2 => ([1,2] : List ℤ).getD (i:ℕ) 0) k = _
  rw [hc,hv]
  exact congrFun (hi k) 0
end Audit14Order
```

```lean
import DirectArrow_W8_ZP_Skolem_And_E09Conductor
open WeierstrassCurve SzpiroConjectureSharp.Corollaries SzpiroConjectureSharp.Corollaries.ConductorCount
open DirectArrowW8Conductor DirectArrowW8Tate
set_option maxHeartbeats 1600000
namespace Audit14Conductor
def smallW : WeierstrassCurve ℤ := ⟨0,0,0,-1,0⟩
def bigW : WeierstrassCurve ℤ := ⟨0,0,0,-81,0⟩
def scale (K : Type) [Field K] [CharZero K] : VariableChange K :=
  ⟨Units.mk0 3 (by norm_num),0,0,0⟩
theorem iso (K : Type) [Field K] [CharZero K] :
    scale K • bigW.baseChange K = smallW.baseChange K := by
  ext <;> norm_num [variableChange_def,scale,bigW,smallW,WeierstrassCurve.baseChange, WeierstrassCurve.map, Units.val_inv_eq_inv_val] <;> field_simp
theorem deltaBig : bigW.Δ = 64*3^12 := by decide
theorem deltaSmall : smallW.Δ = 64 := by decide
theorem scaleNotMinimal : ¬ IsGloballyMinimal bigW := by
  intro h
  have hh := h (scale ℚ) smallW (iso ℚ).symm
  rw [deltaBig,deltaSmall] at hh
  norm_num at hh
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
theorem modelAtThree : IsModelOf (smallW.baseChange ℤ_[3]) ((bigW.baseChange ℚ).baseChange ℚ_[3]) := by
  refine ⟨scale ℚ_[3], ?_⟩
  simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map] using iso ℚ_[3]
theorem expZero : conductorExponent ((bigW.baseChange ℚ).baseChange ℚ_[3]) = 0 := by
  apply conductorExponent_eq_zero_of_good modelAtThree
  have hv : (smallW.baseChange ℤ_[3]).Δ = (64 : ℤ_[3]) := by
    simp [WeierstrassCurve.baseChange,deltaSmall]
  rw [hv]
  intro h
  have h' : (3 : ℤ_[3])^1 ∣ ((64:ℤ):ℤ_[3]) := by simpa using h
  have hd := (PadicInt.pow_p_dvd_int_iff (p := 3) 1 (64:ℤ)).mp h'
  norm_num at hd
theorem notRadical : conductor (bigW.baseChange ℚ) ≠ AbcInequalityRationals.AbcStatement.naturalRadical bigW.Δ.natAbs := by
  have hΔ : bigW.Δ ≠ 0 := by rw [deltaBig]; norm_num
  let p : Nat.Primes := ⟨3, by decide⟩
  have h0 : localExponent bigW p = 0 := expZero
  have h3 : ¬ 3 ∣ conductor (bigW.baseChange ℚ) := by
    intro hd
    exact (prime_dvd_conductor_iff bigW hΔ p).mp hd h0
  intro h
  apply h3
  rw [h,deltaBig]
  change 3 ∣ ∏ p ∈ (64*3^12 : ℕ).primeFactors, p
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩)
example : (0:ℤ_[3]).valuation = 0 ∧ (3:ℤ_[3])^12 ∣ 0 := ⟨PadicInt.valuation_zero, dvd_zero _⟩
end Audit14Conductor
```

</details>

The wiki submission used agent `gate-b-audit-14` and topic `wave-8-part-1`. One entry was published, `20261210-171559_gate-b-audit-14_wave-8-part-1_8d47.md`, SHA-256 `02968533a9626000ee819ee9a1078829a6d34724a520c4e17061c32d7a517237`. The post-submission command `uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math` exited **0**. It passed ten attack checks, the arithmetic framework and the B13 SymPy certificate, and validated 19 pages, 41 archive inventory rows and 75 ledger/archive pairs with 2 pending entries and **zero broken internal links**. The dedicated privacy check covered both audit deliverables. It found **zero** machine paths, private account identifiers or session links. [Validator scope](../../wiki/tools/validate_wiki.py#L161-L183) · [Entry and link validation](../../wiki/tools/validate_wiki.py#L203-L253)
