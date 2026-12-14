# Wave 23 · Row 31 · PhaseTests discharged in Lean 4.34.1

**All three phase obligations are proved.** The [assembly](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests.lean#L29-L36) now exports the following two theorems.

```lean
Row31.phaseTests_proved : Row31.PhaseTests
Row31.fromChartsOnly : Row31.ArithmeticCharts → SkolemPositivity.Statement
```

The first theorem has no premises. The second still requires the arithmetic charts. The full type of `fromChartsOnly` compares **false** against the [archive theorem](../../statements_only/statements_only/SkolemPositivity.lean#L201-L213). **Gate C kernel delta is 0/6 anchors and 0/41 files. Gate D delta is 0/6 anchors and 0/41 files.** This work adds no paper credit.

| Obligation of `Row31.phaseTests_of_QE` | Inhabitant | Full kernel type comparison |
|---|---|---|
| `Row31.Hermite.Sym.KernelSpec` | [`Row31.Hermite.Sym.kernels_proved`](../lean_direct/row31_phasetests/Kernel.lean#L89) | true |
| `Row31.Phase.Encode.Reflection` | [`Row31.Phase.Encode.reflection_proved`](../lean_direct/row31_phasetests/Reflection.lean#L58) | true |
| `Computable₂ Row31.Phase.Encode.run` | [`Row31.Phase.Encode.run_computable`](../lean_direct/row31_phasetests/DecisionCode.lean#L99) | true |

The [earlier report](astra63_w23_lean4341_row31_phasetests.md) describes the starting reduction at `5066bb4f`. [W23-P5](astra63_w23_triage_p5.md) identifies the fraction division invariant. The 26 existing support modules, the [v2 interface](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2238-L2251) and the archive are unchanged. Thirty new support modules contain 3,453 lines. Both existing conditional declarations remain available.

## 1. LOAD-BEARING PROVED

### 1.1 · Division on interpreted fractions [theorem | kernel_verified | universal]

Fix a real valuation `v`. [Fractions](../lean_direct/row31_phasetests/Fractions.lean#L13) requires every stored denominator to evaluate to a nonzero real (`Regular`). The divisor satisfies [`UnitLead`](../lean_direct/row31_phasetests/Fractions.lean#L133) when it is regular, nonempty and has interpreted coefficient one in its last **stored** slot. A dividend can have arbitrarily many leading zeros. A divisor with leading zeros first passes through the trim and monic procedure.

For every such dividend `p`, divisor `q` and fuel `n ≥ p.length`, [`divAux_spec`](../lean_direct/row31_phasetests/Division.lean#L56) proves that both output lists are regular and the remainder has fewer slots than `q`. Write brackets for interpretation in the real polynomial ring. For output `(a,r)` the proof gives

$$[r]+[q][a]=[p],\qquad \deg [r]<\deg [q].$$

[`cancel_slot`](../lean_direct/row31_phasetests/Division.lean#L14) computes the removed coefficient after subtraction at exactly the index that `take` discards. With a zero dividend head the subtraction vanishes and the slot still disappears. Each recursive call decreases the stored length. [`Division.strict` and `divide_eq`](../lean_direct/row31_phasetests/Division.lean#L88-L99) use `degree` with bottom for the zero polynomial and the uniqueness of Mathlib monic division. This includes constant monic divisors. The quotient and remainder agree with `/ₘ` and `%ₘ` respectively.

### 1.2 · Euclid, trace and inertia [theorem | kernel_verified | universal]

[Euclid](../lean_direct/row31_phasetests/Euclid.lean#L123) verifies symbolic normalization on the branch selected by the valuation. Inversion follows a nonzero test. The gcd divides both inputs and is a Bézout combination of them. [Squarefree](../lean_direct/row31_phasetests/Squarefree.lean#L36) obtains the monic `Reduced` certificate for the actual computed quotient by the gcd with the derivative. Its `trace_spec` computes the trace by summing the appropriate coefficients of the shifted remainders.

[Pivot](../lean_direct/row31_phasetests/Pivot.lean#L74) verifies the diagonal-first search. When a nonzero off-diagonal entry is selected, the two diagonal entries vanish. Symmetry gives the sum vector a nonzero self-pairing equal to twice the off-diagonal entry. [Schur](../lean_direct/row31_phasetests/Schur.lean#L69) identifies the next table as the Gram matrix of the projected family and propagates denominator validity. The no-pivot case has zero Gram matrix, including when the active family is empty.

[`inertia_spec`](../lean_direct/row31_phasetests/Inertia.lean#L88) keeps the ambient bilinear form fixed. The induction preserves containment in each submodule in both directions. Using the previous pivot's orthogonal complement as that submodule proves orthogonality to the recursively produced family. Using the span of the final family shows that the same number of vectors still spans. For a starting power basis this produces an orthogonal basis, so [`signs_eq`](../lean_direct/row31_phasetests/Kernel.lean#L14) identifies the sign sum with positive minus negative inertia, including degenerate weights.

[`signature_spec`](../lean_direct/row31_phasetests/Kernel.lean#L72) and `squarefree_spec` supply the two continuation equations of the [original KernelSpec](../lean_direct/row31_phasetests/Recover.lean#L15-L22). The existing [trace signature theorem](../lean_direct/row31_phasetests/Signature.lean#L246), [root signs](../lean_direct/row31_phasetests/Moments.lean#L113), [weighted recovery](../lean_direct/row31_phasetests/Recover.lean#L98) and [cell proof](../lean_direct/row31_phasetests/Cells.lean#L185-L201) then certify real formula elimination. The executable uses Hermite–Sylvester signatures and moment inversion. It needs no separate Sturm-chain implementation.

### 1.3 · Reflection in both directions [equivalence | kernel_verified | universal]

For every guarded datum, every query number and every feasible shape, [`patterns_proved`](../lean_direct/row31_phasetests/Reflection.lean#L46) proves the exact [PatternSpec](../lean_direct/row31_phasetests/Scope.lean#L121-L126). In the forward direction [Slots](../lean_direct/row31_phasetests/Slots.lean#L67) decodes paired real coordinates and relates padded Horner evaluation to the polynomial and sample values. [Frame](../lean_direct/row31_phasetests/Frame.lean#L43) checks distinct nonzero bases, the declared degrees, the first $2k$ samples, the positive radius and its inverse. The nonempty dominant mask achieves that radius and is exactly the maximum-modulus set. In reverse, [Pack](../lean_direct/row31_phasetests/Pack.lean#L63) constructs the valuation from a sample with the auxiliary unit slot prescribed, preserving the required tail.

[Bindings](../lean_direct/row31_phasetests/Bindings.lean#L101) shifts the slots under the correct quantifiers, realizes arbitrary phase coordinates and treats a fresh real threshold separately from a supplied natural cut. [BalancedSlots](../lean_direct/row31_phasetests/BalancedSlots.lean) and [Danger](../lean_direct/row31_phasetests/Danger.lean#L59) recover the three distinct dominant linear rows, conjugate coefficients and unit orientation. Taking the absolute imaginary part accounts for both signs. The equality case at $7A=B$ stays on the dangerous side.

| Query | Condition on the sampled presentation |
|---|---|
| 0 | No fixed top |
| 1 | A fixed reference admits a strictly negative leading value |
| 2 | A fixed reference admits a real uniform threshold |
| 3 | Dominant count six and a balanced witness with $E<0$ or $E=0$ and $7A\le B$ |
| $n+4$ | A fixed reference satisfies the uniform lower condition at $n$ |

[`question_spec`](../lean_direct/row31_phasetests/Reflection.lean#L35) handles these five cases and `reflection_of_patterns` transports the per-shape equivalence through enumeration. Thus for all guarded `d` and all `n`, the sentence is true exactly when `query d n` holds. The resulting [`Row31.run_correct`](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests.lean#L29) applies to the original `Encode.run`.

### 1.4 · Computability of the exact evaluator [theorem | kernel_verified | universal]

[Machines](../lean_direct/row31_phasetests/Machines.lean) interprets a natural number as a Mathlib `Nat.Partrec.Code`. A realizer of a function must, for every realizer of an argument, terminate with a realizer of the result. This handles a continuation by its program number without comparing functions. `Code.eval_part`, specialization by `Code.curry` and partial-recursive composition prove the application and abstraction rules. [Loops](../lean_direct/row31_phasetests/Loops.lean#L52) realizes recursion on the natural input by `Partrec.nat_rec`, including steps returning continuation codes.

For terms, quantifier-free expressions and formulas, each recursive child has a strictly smaller natural code than its tagged parent. The three `limit` lemmas prove the folds by bounded iteration with more steps than the input code. [SentenceCode](../lean_direct/row31_phasetests/SentenceCode.lean#L203) covers the actual sentence constructor. [BranchCode](../lean_direct/row31_phasetests/BranchCode.lean), [EuclidCode](../lean_direct/row31_phasetests/EuclidCode.lean), [InertiaCode](../lean_direct/row31_phasetests/InertiaCode.lean) and [DecisionCode](../lean_direct/row31_phasetests/DecisionCode.lean#L92) cover the branch combinators, polynomial operations, pivot recursion, moments, cell and clause calculations, recursive elimination and integer evaluation.

The [`code_proof` tactic](../lean_direct/row31_phasetests/ProgramTactic.lean) constructs Lean proof terms from program lemmas and instances. Each resulting proof goes through the kernel. [`Standard`](../lean_direct/row31_phasetests/Codes.lean#L27) equates the data representation with canonical `Encodable` numbers at the boundary. [`toComp₂`](../lean_direct/row31_phasetests/Codes.lean#L113) applies the function realizer to canonical inputs, proves that the result is the expected encoded Boolean, and supplies totality. This yields `Computable₂ Row31.Phase.Encode.run` on **all** data and query indices. Only semantic reflection requires the guard.

### 1.5 · Closed phase program [theorem | kernel_verified | universal]

The unchanged [conditional reduction](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests.lean#L19-L22) now has all three inputs. The witness is [`Phase.program`](../lean_direct/row31_phasetests/Dispatch.lean#L53), with the early dispatch and the general guarded route. When the real-threshold query succeeds, [`trial_total` and `firstCut_comp`](../lean_direct/row31_phasetests/Program.lean#L41-L68) certify the terminating search for a natural cut from zero. The true branch supplies an existential presentation. The false branch applies to every presentation, including the independent quantifiers over real $x$ above the cut and natural $m$ in its uniform alternative. The v2 specification imposes no claim about a nonexistent presentation.

The proof of `Row31.phaseTests_proved` has no solver dependency. [`fromTrusted`](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2681-L2686) consumes this witness together with the remaining charts to give the one-premise theorem below.

### 1.6 · Kernel evidence [theorem | kernel_verified | instance]

The existing AWS worker ran Lean **4.34.1** at `5045d0056413266e57c625dcd7c365b10e377c52`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` and `openai/math` at `0a7d702ba75db81ba09de7600adeefcd637588c1`. The executable version, Mathlib HEAD, pinned manifest and solver source and object were checked. The fresh stage was `row31_phasetests_discharge_0319z`. Its code directory preceded the frozen dependency paths. No local Lean or Lake build, provisioning, archive service retrieval or Bedrock calls were used. Bedrock spend was $0.

All **30 new modules and the updated assembly** compiled under `-j2 -DautoImplicit=false -DwarningAsError=true` with exit 0. Each final source, object and compile log matched a successful attempt. Each corresponding `leanchecker -v` run returned 0 with the expected module name and an object digest matching the checked file. The 26 unchanged modules reused the earlier strict build. Their copied sources, objects and recorded checker hashes agree with the [prior inventory](astra63_w23_lean4341_row31_phasetests.md#16--custody-and-kernel-receipts). The standalone `Tests` module is outside the assembly import tree. The two new audit helpers compiled and passed `leanchecker -v` separately.

**Full types.** The driver uses `Kernel.isDefEq` on `ConstantInfo.type` as stored, with no binder removal or universe substitution. It looks up the archive theorem only as a type reference, checks the ordered literal conjunction and its permutation control, and builds the expected one-premise type by adding a single arrow to the target. Both requested roots and all three obligations match their full expected types.

**Reachability.** The driver starts from each theorem independently in the private environment. It traverses `getUsedConstantsAsSet` and all mutually defined inductives with a distinct-name worklist. It checks the axiom allowlist, unsafe and partial declarations, `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler` and the exact archive proof name before replay. The archive source retains its original placeholder at line 213. The proof closures exclude it. No `native_decide` occurs in the new or updated project sources.

| Root or union | Declarations including roots | Permitted axioms | Custom / unsafe / partial / banned | Solver | Archive proof |
|---|---:|---:|---|---|---|
| `phaseTests_proved` | 67,040 | 3 | 0 / 0 / 0 / 0 | no | no |
| `fromChartsOnly` | 146,171 | 3 | 0 / 0 / 0 / 0 | yes | no |
| Both plus `Row31.run_correct` | 146,172 | 3 | 0 / 0 / 0 / 0 | yes | no |

The driver verified that the first closure is a subset of the second and contains all three proofs plus `patterns_proved`. It replayed the union once through `(← mkEmptyEnvironment).toKernelEnv.replay`, with no preloaded mathematical declarations. It checked that the two roots, the correctness theorem, the solver and the four obligation and pattern theorems were present with identical stored types in the rebuilt kernel. The archive proof was absent there. The fresh replay exited 0.

#### Assembly output

```text
'Row31.phaseTests_of_QE' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.fromChartsAndQE' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.Hermite.Sym.kernels_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.Phase.Encode.reflection_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.run_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.Phase.Encode.run_computable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.phaseTests_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.fromChartsOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### Full comparison and fresh replay log

```text
Lean 4.34.1 imports 12652
full defeq SkolemPositivity.statement vs SkolemPositivity.Statement true
full defeq SkolemPositivity.statement vs literal ten true
full defeq SkolemPositivity.statement vs reversed first nine false
full defeq Row31.Hermite.Sym.kernels_proved vs Row31.Hermite.Sym.KernelSpec true
full defeq Row31.Phase.Encode.patterns_proved vs Row31.Phase.Encode.PatternSpec true
full defeq Row31.Phase.Encode.reflection_proved vs Row31.Phase.Encode.Reflection true
full defeq Row31.Phase.Encode.run_computable vs RunTarget true
full defeq Row31.run_correct vs CorrectTarget true
full defeq Row31.phaseTests_proved vs Row31.PhaseTests true
full defeq OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct vs Row31.EVSpec true
full defeq Row31.fromChartsOnly vs ArithmeticCharts -> Statement true
full defeq Row31.fromChartsOnly vs ArithmeticCharts -> archive type true
full defeq Row31.phaseTests_proved vs SkolemPositivity.statement false
full defeq Row31.fromChartsOnly vs SkolemPositivity.statement false
full defeq Row31.phaseTests_of_QE vs PhaseTests false
full defeq Row31.fromTrusted vs ArithmeticCharts -> archive type false
phase axiom Classical.choice
phase axiom propext
phase axiom Quot.sound
phase closure=67040 axioms=3 custom=0 unsafe=0 partial=0 banned=0
phase solver=false archiveProof=false
charts axiom Classical.choice
charts axiom Quot.sound
charts axiom propext
charts closure=146171 axioms=3 custom=0 unsafe=0 partial=0 banned=0
charts solver=true archiveProof=false
union axiom Classical.choice
union axiom Quot.sound
union axiom propext
union closure=146172 axioms=3 custom=0 unsafe=0 partial=0 banned=0
union solver=true archiveProof=false
replayed Row31.phaseTests_proved
replayed Row31.fromChartsOnly
replayed Row31.run_correct
replayed OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct
replayed Row31.Hermite.Sym.kernels_proved
replayed Row31.Phase.Encode.patterns_proved
replayed Row31.Phase.Encode.reflection_proved
replayed Row31.Phase.Encode.run_computable
fresh kernel replay passed 146172 declarations
```

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 · One arithmetic premise [implication | kernel_verified | universal]

The only Tier-1 dependency of the composition is [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct]. Its full type is definitionally equal to `Row31.EVSpec`. The [one-premise composition](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests.lean#L35-L36) uses this theorem through the unchanged v2 bridge.

**Open.** [`ArithmeticCharts`](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2648-L2665) requires a computable seed, partially recursive request and response procedures, and the accompanying validity, rank and hit predicates. [`SeedSpec`](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2526-L2531) must cover every sufficiently late small dominant value for the chosen gap. On a valid node a realized request must exist. Every proper closed cut with a positive price must receive a terminating response with rank decrease and coverage up to excess. Correctness of the cut is a premise only for preserving child validity. No chart witness is supplied here.

### 2.2 · Division controls [theorem | unchecked | finite_test]

An independent test file applied the original `divide` to exact integer-term fractions, checked output lengths and nonzero denominators, and compared coefficients by cross multiplication. Its eight Booleans all equal true. In particular, $(X^2+0X^3)/(X+1/2)$ gives the three quotient slots $(-1/2,1,0)$ and the single remainder slot $1/4$. The other controls remove the padding, shorten the dividend, use divisor one, start with an empty dividend, use $X-1/2$ with denominator $-2$, reject an incorrect expected remainder and reject a zero denominator in the comparator.

These `#guard` controls are execution evidence. The universal division proof is in §1.1. No throughput, complexity bound or practical run of the full higher-order recurrence family is claimed. The theorem establishes total computability even though the formula sizes and intermediate codes can be very large.

## 3. HUNCHES & UNEXPLORED BRIDGES

None used. The arithmetic contact and chart constructions discussed in [W23-P5](astra63_w23_triage_p5.md) remain separate research questions. The phase proof gives no estimate on the cost of a moving zero fibre.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

No new mathematical refutation. The type controls returned false for the old conditional phase theorem against `PhaseTests`, for the two-premise bridge against the one-premise goal, and for the new one-premise theorem against the bare archive type. Reversing the first nine conjuncts also returned false. The deliberate wrong remainder and invalid fraction were rejected in the finite checks. These results delimit the claims made here.

## 5. DO-NOT-REDO & KILL CRITERIA

Keep the exact guard and unsaturated relation test. Retain the distinction between padded dividends and normalized divisors, the zero-remainder degree convention, both signs of the imaginary component and equality at seven. Preserve the independent real and natural variables in the false branch. Reject any closure that erases a premise before comparison, reaches the archive proof, adds a custom axiom or conditions response termination or rank descent on cut correctness. The next substantive target is a closed proof of `Row31.ArithmeticCharts`.

### Reproduction and receipts

The report uses the input snapshot `5066bb4f81ac380503474682eb0d0b29cd9e2d6f` for the original reduction. The shared checkout advanced during the sprint. At the custody check the W23-P5 triage matched `c086af6749608e5e89c0bad258512b336836a474`. All 41 archive Lean members agreed byte for byte with the original tar, the working files and the input snapshot. The 105 non-README payloads passed the frozen manifest. The historical README digest matches `6ab5447` and the current README matches the input snapshot. No protected bytes were changed.

Build in the pinned AWS code environment with the fresh directory first in `LEAN_PATH`, the unchanged v2 object, archive object and frozen dependency objects available. The 30 new files are ordered by dependencies in the inventory below. The checker receives a dotted module name. The assembly and audit helpers have no directory prefix. Use a separate fresh output directory for each attempt and expose only the successfully compiled objects to later imports. The abbreviated commands show the final object locations.

```sh
set -eu
check_module() {
  lean -j2 -DautoImplicit=false -DwarningAsError=true -o "$1.olean" "$1.lean"
  leanchecker -v "$2"
}
for name in Fractions Division Euclid Squarefree Pivot Schur Inertia Kernel Slots Frame Pack Bindings BalancedSlots Danger Reflection Machines ProgramTactic Codes Loops ListCodes TestsCode TermCode QFCode FormulaCode TermOps SentenceCode BranchCode EuclidCode InertiaCode DecisionCode; do
  check_module "row31_phasetests/$name" "row31_phasetests.$name"
done
for name in DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests Comparison DivisionControls; do
  check_module "$name" "$name"
done
lean -j2 -DautoImplicit=false -DwarningAsError=true --run SprintAudit.lean > replay.log 2>&1
```

#### Inputs and audit files · SHA-256

| Artifact | SHA-256 |
|---|---|
| `attacks/wave-23/astra63_w23_lean4341_row31_phasetests.md` | `fca8a6447a7165861254c9242b09642fe69387592d1709e42afbdf42a60bfd7d` |
| `statements_only/statements_only/SkolemPositivity.lean` | `f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7` |
| `attacks/lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean` | `f83b183c31012721f6856dead119ecdd62ed60f206a445d0e7bff3deeea3e8d5` |
| `trusted_imports/MANIFEST.json` | `723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92` |
| `attacks/wave-23/astra63_w23_triage_p5.md` | `feec19f847d09118f86129879d649d220475e4e0e2e1770258eca5a982215179` |
| `attacks/wave-15r/statements_only.tar` | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| `attacks/lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests.lean @ 5066bb4f` | `68d01f6eb90fda3be94315d1f3dfa99f5c48676cc0d7cf9538713cb1bbf6f24e` |
| `SkolemPositivity.olean` | `abfe72ec910222bf4085822c570483832aa4548c0ac26ee7f494153fbb7324c1` |
| `DirectArrow_Tier1_SkolemPositivity_Row31_v2.olean` | `a3a85546fef621d9f839de8e9d178eb3fff4f172a7983c3b2822c9a0ee38aecf` |
| `SolverTheorems.lean` | `cabe0dec029782e45f1692036f313fb00fe6a5125a5968f0baf5385281a377b1` |
| `SolverTheorems.olean` | `a868f9870193e8db194a9d2aa4c731cb146a71c5a741ca6d97f6e81fa0956771` |
| `lean` | `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550` |
| `leanchecker` | `ccef1bfe9bfeecea65137d94a69033c1a89f360711f50fa3178e7ba3e696fcbe` |
| `pin2.json` | `14aee6b5af9883dfefaba3c0f06bb56c69b1e8d26560e20c8a8ab4a0ea859254` |
| `source-audit.json` | `9592db367b8d53f921cc35b41b680eee1a43c39588a1204287868af432e23165` |
| `archive.log` | `a27fafe9fafb647c6c883117834b0dac8b7865c6584d14f817b71164c88ca7c7` |
| `v2.log` | `39186e75ad40dba25d3b098c130fac07bb4a80688c6515dbaee8baaf24266f2e` |
| `solver.log` | `68ef33b2610ef6f7ce7ed8b987ccf8930251896dbc558a7cd3a8e01b48dfabbd` |
| `compiled-sources.sha256` | `4245274f1529bc80219a5dcbfb18257993bd6eb2870cf13f60271de5c6b2ba9f` |
| `base.sha256` | `098ba2d82cadcd7bbb924df3e60862d6fcf2270555926fbabddeeab1c0126d39` |
| `check` | `f82a4712ede95f684c3db55bee6428fb78968ec68f1548bae180db03ac1a070e` |
| `verify` | `09a9dbc0830e00e97aa11986ca5077daabfb37104ed68ceaa073c7dbc4565472` |
| `SprintAudit.lean` | `60fd0d55986f96f93aaab1b038fd3bc09a48c6d60351b9322167b048eb05350f` |
| `lake-manifest.json` | `b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168` |
| `replay.log` | `8043c83463c55b3e5c31da93bf643a50468fa1f82cc185f1b35e374450852ddf` |
| `replay.exit` | `9a271f2a916b0b6ee6cecb2426f0b3206ef074578be55d9bc94f6f3fe3ab86aa` |

The `pin2.json` receipt identifies the upstream revision and binary pins. The solver object digest is for the object actually loaded from the previous phase build. `base.sha256` covers the 52 copied support files. The sprint's `check` and `verify` wrappers saved compile attempts and checker receipts. The replay driver ran via `--run`, so it has no separate object. `Comparison` supplies two independently elaborated expected propositions and `DivisionControls` is separate from the driver.

#### Source, object and checker inventory · SHA-256

Each module row lists the literal digests for `.lean`, `.olean` and the verbose `.check.log`. All project sources were compared with their AWS copies. The first three tables contain the new support modules. The fourth contains the updated assembly and the two AWS-only helpers reproduced below. The final table contains the 26 reused modules. Their checker logs are from the earlier build. All 59 recorded checker exits are zero. The 57 project sources total 7,828 lines.

#### Kernel · 925 new lines

| Module | Lines | Source SHA-256 | Object SHA-256 | Checker log SHA-256 |
|---|---:|---|---|---|
| [Fractions](../lean_direct/row31_phasetests/Fractions.lean) | 151 | `f9e4d0015ff3dcb378ec5b9bba004aac72efd8e73feb8399c87f06ec7f8d070f` | `c3b47d64008c1ef48a5c938c738f295e8b4625be52fec8392b8c7de68138dc5e` | `a749f002b4fd6f1be3e01c9963386fed169043ea2505937bcf96339f29400139` |
| [Division](../lean_direct/row31_phasetests/Division.lean) | 101 | `a4423668768502f95588513b45d70d57e0a9346d8c77a9369f1b985f4073ecdf` | `091d10c5f23c662983d1158bf9fc6d1c298de5363f6424d284bb3b01145b0997` | `60eaa87a98308ece091358afe4778d564c80d9a71317d9af133ebba7c8988bb1` |
| [Euclid](../lean_direct/row31_phasetests/Euclid.lean) | 156 | `1519965966f649160e4314c9ade81f64ee529d9e32242eddd8405c1403a4fa0a` | `c78ef985a4c821b26a19776b65299aa594343334e55f33dfd5269a30ac36ccc0` | `6c71f268d38b0651f6977cc12595c00b0243089c2e93d088ad311c304dbabb4e` |
| [Squarefree](../lean_direct/row31_phasetests/Squarefree.lean) | 85 | `5331e51c8f507f952eca67b772b2ac2d3a2d4fb8eaacafab32f107df734110db` | `ea13a6fc08e14a8491214b1e13d4aa74dc7da07a9eac9fc243d71d492c89a5d6` | `fc0003cbd7cd7f503aaa1c5087a85857c397d258d369035d92995aa2e62e14e5` |
| [Pivot](../lean_direct/row31_phasetests/Pivot.lean) | 118 | `b826a3eb0940b9f9ca870fe941002452f8b9eea203f94eca953dd1f5cd965413` | `c2fca6811896e76d14b0b709f9cf220a5e589a44985ce71d4d72cb937c3d6a30` | `4bf6f3a52c57692a0309ef519eb0b7140189a791c87b714d711fbfbf677a88a3` |
| [Schur](../lean_direct/row31_phasetests/Schur.lean) | 102 | `e0ad6e92816c30021b1eda30309f59e5ad5e96a615d09053db17057ed32a08d3` | `8d2af322b1680b565777e473df5672d15d05aea5df257124d781e339e9553451` | `45d9d63593de379c08d77bd5a48be5cf6063f0f1f9b436f33411605c163a4835` |
| [Inertia](../lean_direct/row31_phasetests/Inertia.lean) | 116 | `af2d16b2b9b4145af8221644aa48b9c6dbf92c9a6c69151a335d68a6f5b0c72f` | `dd80f6929e11e35d0d75af9c563a3584a949761680c93588bf2bf01daed7ff27` | `0ac3e2ead2fbd886677a370361f437d830383083704ecfb2b028fe86d23b0fac` |
| [Kernel](../lean_direct/row31_phasetests/Kernel.lean) | 96 | `186f7ac9fd816bf925a26ec8cf8eba721f3b89440fc51c5f62549e1e6b6c2886` | `8b9c3907e77e946dd56c5b08b73fc92d8a2cdd0b384da2aea9b3a19de2f46633` | `a342431f1571b6fc8a53d07ac180afe0880085e4f7d7e9a48917b32059938cab` |

#### Reflection · 811 new lines

| Module | Lines | Source SHA-256 | Object SHA-256 | Checker log SHA-256 |
|---|---:|---|---|---|
| [Slots](../lean_direct/row31_phasetests/Slots.lean) | 149 | `d3005fec38820ce7199afbf9d8fff51c982ac895bab95aa0e0774205839bbccd` | `ee802f3dd6f2e417f044b21d5890f1f07b738a47b346a376e8b9d9ed3c5c22c3` | `036927286830c808aa2e58de7062d1c36ba920eba3ddb2f73b560637e5aa2ddd` |
| [Frame](../lean_direct/row31_phasetests/Frame.lean) | 134 | `9cc1d0b2300cdf2b92165f43e2d0a88c9e9dad8bd64548f1436178893cdd1895` | `c019a9687edf1e5c5ea44bab46c6b92fdbe20e124a2d0f95ac0639fc24778bd1` | `cf40fde1220909765890b5bd564d5b4b5056200216d08f72147e205e1587a393` |
| [Pack](../lean_direct/row31_phasetests/Pack.lean) | 89 | `7dfca481c35d5cdd0a6fd0e663de81a1042d6cdaf6fc162074e6729054d7a00f` | `8bef1709ea8626f3d4c7401d9fc9d8bd1f8a5bd33c9e7fe1114fa1ff6762879a` | `14cab8d07b2a0a32745b5dd2da35d8306c68e185081521265c33ee7e48457ce0` |
| [Bindings](../lean_direct/row31_phasetests/Bindings.lean) | 149 | `a3e539a84305f69596667cd6f290747547ee81be44659b02eb586e511f29c0ed` | `735bebb168b272d01b39db343cfebc694f74f7b53d4e2a0170d03d6bdeac8467` | `a9099c4f3c9ed3179626620fb1289defb1cd3a108b2cb21cbe271a7e6ef0e311` |
| [BalancedSlots](../lean_direct/row31_phasetests/BalancedSlots.lean) | 135 | `ca98ded9df0f913ad1d1c62fe9de89f74d41e91264dfeb0f56c0d5e485c1b661` | `fd00f47440b7e0c610f93686c60658706d8d2131e38ea316e0db9599946cf9da` | `742eb234a4f5cef0d373bf07f2f9cf10367d771ab5038e50e5968751c53f20f2` |
| [Danger](../lean_direct/row31_phasetests/Danger.lean) | 94 | `a9567ed294e5cb7ed4b8f2cb051db04e959e65cbd81333db5920b2bf2dc5c8d7` | `e60212d0d2427c08afa34c9643053a143a618901e56acf75cb72dd7c09776b57` | `be00a48519269ace0a0e648854a99ecc7fde390ed867abf7e0e06308edccba52` |
| [Reflection](../lean_direct/row31_phasetests/Reflection.lean) | 61 | `07179afc053d1f3493f9580a5c7b313b407d519e80eb4d91097bdf8e9cab458b` | `2d76809b6fa86adb9a45671f474fbd1a6e42c278f500aabe50f9574582efb67a` | `a4c444e915a59add9a78fc2ba8f2905479042437ac8d5a3a6260cb74cf410481` |

#### Computability · 1,717 new lines

| Module | Lines | Source SHA-256 | Object SHA-256 | Checker log SHA-256 |
|---|---:|---|---|---|
| [Machines](../lean_direct/row31_phasetests/Machines.lean) | 133 | `ef64586c52ecaec8f2abd72c19127b2ee4d3a3e4b564cfffd445312bb534b516` | `0ac2a2b880155d2e9988de28cd834a13af8c48ec18f9b3b20bd4818dd1647e31` | `c8e35b7f5eb7be6e402124ffe90e0e5ddbd8560019285465acdb54dbc9882af0` |
| [ProgramTactic](../lean_direct/row31_phasetests/ProgramTactic.lean) | 65 | `b24bddce6b78f16bebd32c70c986512bcde8295b467430c861cabdb882bc8310` | `1e49381b4c46de3be24c47d416c728be414b12c7e372570d34b9a4e3057388e5` | `61d80b106fe101557df16d6241b2f83d1e8fb29bca7178f8e902a0e9b2918cff` |
| [Codes](../lean_direct/row31_phasetests/Codes.lean) | 127 | `ead64446d15658fec1d341a09c21e46e87a3c9c63c15632ae5dc77f34df5ca8f` | `9d12edebac8a2f72ea7f1644f963d1f7ae50461c5c576ba12122ba8b728f168b` | `f4dcac6f6d173f1db1b4f9959b9bd19da59e0afe2bfe97194649f4be2ed0109d` |
| [Loops](../lean_direct/row31_phasetests/Loops.lean) | 117 | `8e3835568449bab9891842eb2497878865e7de40fd61e58bf4ecacd28aaf2710` | `18dac8affba633a9be2a380178f62fb222834b3ca67adc2cd12821a515f245ee` | `b0fa9d3062d1128fd680e6ebce9258e60b5111a943a2cc999b9c25864a53cd3e` |
| [ListCodes](../lean_direct/row31_phasetests/ListCodes.lean) | 133 | `da475a119d819fe033ffb5160547815e123cfbee96f03f62fe6b75a99c90c528` | `d24d7d2e42f506f31ccbc5745344bcf9dfe369bc610f9af0b381152ab912a8bb` | `4ac7bbfe75dfd01837a76f4a77d2dd8feb9f523cd819b609e8b430ab2df579a4` |
| [TestsCode](../lean_direct/row31_phasetests/TestsCode.lean) | 89 | `526cd907c192c31251d3a57afe835b41e39e75eee79465c42c0852745be53988` | `788f1f5ad0f8e309ef2826e73c63c61e58a7da2c592de738c2e93f7aa6edf34f` | `2e20f4be4867a2307a198e1224559db650a871d005df5be49675cfcc75fc7576` |
| [TermCode](../lean_direct/row31_phasetests/TermCode.lean) | 105 | `8d975301b210ba596e9716ee2e851e5e8823875a3d359bfd89f55663386911a8` | `cd492acec392d75691650e2a58f101001e6618610cf56563afb334fb4949b85b` | `69300b5a9d99e39c8e32b0a80abf5a8b8ffd8c73f81bfb085811765f86d57bbf` |
| [QFCode](../lean_direct/row31_phasetests/QFCode.lean) | 99 | `d3d68654aa96ab6447fb5a6c6516b3a0345b3740f3a4a84faa32a082536f7522` | `2e9dfe7c7774dcbf2bc43829c996e73944df221a2b28fe8c3eb87058d3141ae5` | `b9f9c463a396e6ce4bcdc13dbe4d80ee2b97d8baf5e054b589bb88cc178dc5d5` |
| [FormulaCode](../lean_direct/row31_phasetests/FormulaCode.lean) | 99 | `6029e73c059554603906dff281676d5cd4314ac08d5b616ed3eb9eecf9bd1d5b` | `6ceafb692ac9288f4ace93218c6892341159becefd4b795b38154f66c3dae86d` | `f4bbdc9bc88a566afe2e047c17cbb32d43c461e30284f15dc85a4d9db1ddd28d` |
| [TermOps](../lean_direct/row31_phasetests/TermOps.lean) | 56 | `dbc72884438681d18fe2d2f7361369c12770bbeb757c50d863443c177306ea3c` | `ddea0eb7561132ca5fdbf58a146796a5ce60c4cbd7561ad3df13bec6e77e5355` | `4d210439de98c787878215e4f9190e933af335a779d152f5f9b01eb8dd400ab3` |
| [SentenceCode](../lean_direct/row31_phasetests/SentenceCode.lean) | 208 | `6c39e4f519e465fd9046aa723cb94a4966d559bf793fd74ce6313905c726c3bd` | `d04731982aa2f7078453884551ff157a8b1436a7ba198e8c8697a54a09411529` | `fd5981baa079a9e8ceaf3bf826af063dd5ff456b778033153ab82bfdb1065da3` |
| [BranchCode](../lean_direct/row31_phasetests/BranchCode.lean) | 146 | `e41e279f1b0c12e4fa36f57bcd9060c5ac266fc04a17cc06655f560eac010349` | `f31f2ecbe07c4d7822dad460f6d5d54bfe3b5ea8dbe223027a50cd86d36ce786` | `86bf8b84507b6a4f9eb6dc1fb0bd610045c3500cfd1629626f873dca2a0fa9f4` |
| [EuclidCode](../lean_direct/row31_phasetests/EuclidCode.lean) | 107 | `beab107be439413cbe055d2240d3076b184e6d9d8921f5edfe13aa1cce00a738` | `312b4f7f42d506fb199e7795e64ff7d46cee57d0775e92465e39fd720086e5b3` | `2da992b6fabbe63460b89f80f708c5175dfb7e8caf6ac8735d7a73c0ffc7c8db` |
| [InertiaCode](../lean_direct/row31_phasetests/InertiaCode.lean) | 133 | `1922fbb5d4b242704c2d2233b0f561839054189c89cc49020e81f9fa1d601eb1` | `d194889d92de004502c3e6a61e38284e607531b8e3ad42cec54e79d2e3673288` | `39a1f59ce8421b23d48738fa8ff96881f0bb9937d5006da8e06dc0d510679f15` |
| [DecisionCode](../lean_direct/row31_phasetests/DecisionCode.lean) | 100 | `d0957e5e035ce72d988ee1155cd4587705b13bf7d6489ff6d69b0fec05fe333a` | `0d2781c0ca939c2c44eb7c20f87e61f2bd372c5f22ea52bd802ad20704986ba9` | `c7d67c44a9c3983c09ede86bd711418a1c47400c7f2c85a969612191b1674bf8` |

#### Assembly and auxiliary checks

| Module | Lines | Source SHA-256 | Object SHA-256 | Checker log SHA-256 |
|---|---:|---|---|---|
| [DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests.lean) | 47 | `848930f24c4d06ad65978604cdfcaeb20f4adcd7faafa104f47c2b43cd32e2dd` | `578f468f26eb1ad7dd5ba02207467f8f82d9477c44212e6b82f553a11ee1df30` | `d45757053dbd9d3145be483b55b4e5589a90c35ee6d942a940c2de502357aa1b` |
| `Comparison` | 6 | `55b52fd01f697d884132d4d3ac6dd6dd3ecea1f48437c9c115d18d43b42906c9` | `2a0922144212236e4db09df607edf6e950e63db1e62ec13326b15018f1b713f4` | `ace57a06f7fff9e866b2110c60d0af0b8a2cb7fd8fe9b1f8be73760dae4414e0` |
| `DivisionControls` | 28 | `c7f6e0556bbe702bcc66110b42dac55d96f5cf623b4b8dd2e5e0899f7fa3a4fd` | `5f5a867e2b47e905a98274ec5fd8259ae3bb0a1a40ed3ecf968b910f03888a7b` | `a10ab41509171b0096504d2b97c5bb00bfa597a8bbc4fc13cff97b2592c5503c` |

#### Reused support modules

| Module | Lines | Source SHA-256 | Object SHA-256 | Checker log SHA-256 |
|---|---:|---|---|---|
| [Angles](../lean_direct/row31_phasetests/Angles.lean) | 98 | `df21b55e81d218f4be483e4e350e555c13cb8e37359ebf254b0a30abe7614fa3` | `f112e5b3223245551aa91a3e9e833d5d37b5ac9940574ed02038eac28696949e` | `ab6b8564abf55a041b45d0a25479ccd354eb7ef2cffab34909a942f6012b65db` |
| [BoundedWalk](../lean_direct/row31_phasetests/BoundedWalk.lean) | 278 | `ee72af5f14ac1952c6b2abe3092f2f9313d7ee169aaeeac38675c352ad795aae` | `5964ecfb376b941c3112c0c6b278a8641386bbce73fdebe20f8a78fe4fa8cdf5` | `8af9d5ca634c855cf4f7aab2321374e4baedd9d7607a2a35a3cf6fdef03a6d42` |
| [Cells](../lean_direct/row31_phasetests/Cells.lean) | 204 | `faf2954ee4e881ac42331e47313feaee97ac39d67c0e2338abb3209ac44a62af` | `cad0ae5fac1c544ac6cda38a4b5a7e147ad867e9d32c1e45331f9e68d22689a4` | `f5a8cb07185ddaa91a128fc585d22701658b1908e78f76e5e3f57a40928e3312` |
| [Compile](../lean_direct/row31_phasetests/Compile.lean) | 162 | `a7a6049c91f1143679a265b041519d7389c1eb84dd1326c1ab44608c42562697` | `c0dc0d19a15d07169d4752dc2a6e2b8d43ebae709f1e2e3d677800137b8f44e7` | `620abfec1d8dc2995942d401eaceef91f96b8b96ca4e1b9da544af42c6febf61` |
| [Critical](../lean_direct/row31_phasetests/Critical.lean) | 272 | `6b4566641b366f3f6b2baa1aa76ec2bb408e070a858a5a8784038473c610dd9f` | `14035895c17b1aecfa10d0102e8716ebc6070b5e6d4bcb2522873ed0154afb9e` | `dbd3cd77ca0fea8ec3dd597015e1576d46fcf7653df468c8e0415224ec5cb956` |
| [Dispatch](../lean_direct/row31_phasetests/Dispatch.lean) | 73 | `5f06c2031ae6e160e2e54ae4c1f531262de80501a8c21e12de5f76bc076a4add` | `3de5c366c33dcf8904da903ce0f9e11549540c42deb16f57da6eba76955484e4` | `cf0a6e56f93f11f64491c4ddee6e4c91cb46553087962302a1c534a6b32c718f` |
| [Enumerate](../lean_direct/row31_phasetests/Enumerate.lean) | 92 | `309b4577d37ebada66a7e68251ca725573c449693ebdfb7f0ed36775eb6c60b7` | `d94b6c819ae7037ad1e8a25595988b0ef3b4d011dd8f985fb61eb560ba1f79f0` | `38a1c3b0d4a23119c916169b121298bb1cef8206ab66d00d7c848073a832c378` |
| [Guard](../lean_direct/row31_phasetests/Guard.lean) | 122 | `e168b2c01801ab1533cbe0cbf387f3d391eb83e772c713de0e7b4164cc2432c7` | `93f6af9f2ee5d2545df240f68b20ba9382bc3439abb4f65fb8bf1ee6a62ebfb7` | `552cbc42033a5f08afbaa67ebf5aa5ba30d913ebf65ccb5a7110ff8e38ae8734` |
| [Height](../lean_direct/row31_phasetests/Height.lean) | 240 | `53d680ac88c1a611c6b6c14146cbea0e8ab84df22b2a0f574b6c089174458f69` | `dd7f919fc02b0988de0397ed699fd63b8d17f717be45f1a32c994d236dbccc54` | `3fcd1565f676d06eca27f371af21e1e8375513d6a2d888bfa7a5548676313136` |
| [HermiteQE](../lean_direct/row31_phasetests/HermiteQE.lean) | 252 | `8a67ef2d7e7b879bd11c0d81e5cca9da339a9e054fb7c23d8dd53ef3a4d4b4f4` | `37edfa2a28ccee8a3ed9e7022c1d991540f6c7ae3daf3a5b951a7d9dcab44815` | `1cb8bde7327ad3a467134bb6cfff1b58656632a845d72669fb3a4bd77b9b1657` |
| [Moments](../lean_direct/row31_phasetests/Moments.lean) | 136 | `501188bff68b03d1b90b0072f4b51297e46bf39bcc1bdffc47859ed326428824` | `fabd1b40f68372adb56027bf78cc16c874999db976dda0741fa97951f541b28b` | `62d74d87464b951fcfe7a7112d93df22aff29efe0da081244e852d296517d456` |
| [Normalize](../lean_direct/row31_phasetests/Normalize.lean) | 148 | `a6dbd3ebe08858b8a849c5e5ecced0b6840b6c36dd7ccc762ed4cd22a5272308` | `79cdda3cab80a4f9778a18014c9aebc985c96ea17d659a03b71510e8e3af123b` | `d9f02834d84f08cf080e20e275d6abb0c33ee589fde3d717ac32f58c2c6dc91f` |
| [Orbit](../lean_direct/row31_phasetests/Orbit.lean) | 262 | `98516f2c421b79f267a0f8bf7568c26da3124370061f4d41dbc85044cfa202e0` | `7093e494edd05e00ef781d31e964f89c3a085a855987d9dfb1315e455b9080af` | `6adfca94fbfefafea081bf23dc30184ee8e5dfb0c48cf05bcc2d290a0f3cb86c` |
| [Polys](../lean_direct/row31_phasetests/Polys.lean) | 135 | `c069b394651cb12490ae12fd74f6a10b04d0753ea68018528988ce2057ed0a99` | `3b0cc05988a736a00e5f68c7302291145d7a12b6882d887c55a0f556556b3be2` | `ffc1fa869c96ba7fd05af081cae4a65b89fb328afaae4086de4df0ea5234aff4` |
| [Presentation](../lean_direct/row31_phasetests/Presentation.lean) | 121 | `9aeb57a2f61c5d90761a44ba3a28ff87b9f62e5734128b532dbbc05996d4c8d0` | `a72e2f4fa138659b43fcf00701cf30f96d8d6ab70f5dee9e9c35ee12ed7ebebb` | `e00b72c14a50b40a215775a09a6de1e1aeb56574b26f6f00f5e3761a7c19d72b` |
| [Program](../lean_direct/row31_phasetests/Program.lean) | 153 | `76e2ca4293b3901e88b4cd15c66616b6a7dae90d447ea789e716898b2a6c9d44` | `9ad975c36e66119d211a5c21651f3a9ef521063c490430a1f5e7dd906862470f` | `67bbfa294e78df67302094efa4c73885ed7b1fa25a121caf36a165a8469ae6ed` |
| [Queries](../lean_direct/row31_phasetests/Queries.lean) | 172 | `2d813c57f541c905e702429d1223ca3138d73fbbdbbb8821d71b94ec14840d31` | `33a415ede61a52ddc25e2ae39da1010d5702ef8b785d784482cb98dbe8ffd645` | `936ea7397059b20c7e71f70e1f869450e88a076f074bcf560775e4ddac924147` |
| [Recover](../lean_direct/row31_phasetests/Recover.lean) | 108 | `fc7f49e31294b07d6767d7b53c00de2ce9cfd4ecfcdb67cc3b5079f6a22aa5d0` | `4c81275bf16cc5f42654a5ca43fd41ea300b343cb193c717a5432193e3f2ed53` | `f4772313598255b29cc48823919fee16052367ed8aea04c1ea7a63c49986e438` |
| [Sampling](../lean_direct/row31_phasetests/Sampling.lean) | 154 | `d84810d23541a472eae52980a79560a681e6434b5095750e1848a2d7879e7a26` | `8d6444b8635cfb76c3440cb47277720969528e46f82d58d7d8625facd13aaeef` | `38ac39b0b10a6bf7cafff0cbbc9e0ce7f2619054f0431c33d6f16e75042b6ec9` |
| [Scope](../lean_direct/row31_phasetests/Scope.lean) | 141 | `f02e05641aef52ae12a0975aef9b705099b36841333479b8a90a57854d0a3823` | `47490f2b2cfe3f810f0b050c488955e41950554b63cd2bc21c26c08f73ee7cf0` | `b0898ee3ab895d040569636c8dcf315bbf1cd1e94be990bf3dc1ba97d433e80f` |
| [Signature](../lean_direct/row31_phasetests/Signature.lean) | 254 | `547cdbc4a1cbaeff98b8d47336bc94ce0b57fee87dfafd6c102c32bb1e4c7471` | `f46429768d2a19a4c083e9173027e830d6240ca68682c667c39aef6be665d2bb` | `b3832be78aa5b62a49f79ce6d0052f63d04a1922d35219a294c5fcbc48538bc3` |
| [Small](../lean_direct/row31_phasetests/Small.lean) | 94 | `b3d4dce0677abadd4eb1f0d3e1ffe3dff013781281483710537171a47399cd2f` | `7683154bfbbd6587f3259841499a045e868d30c6f4e53e125e5921e78264b1bf` | `18da3d6b5205fe74c1c9137cb43d6624bc93714040bccafc90866c0cc54c2fcf` |
| [Symbolic](../lean_direct/row31_phasetests/Symbolic.lean) | 369 | `5a56cd1a09c8772f884d631ba362106c7f578f43c0f1844f14b9e66b09417961` | `16103a954c4e3ec43d0c235053b8301d6d0fe70de15d576f29c4ce1d1413064f` | `e1ba1ca9e9b39ba0425d565adbaf5e38596e06911da16018bceeea97fd8bcc12` |
| [Tests](../lean_direct/row31_phasetests/Tests.lean) | 89 | `0a7a4efc32c496f580a5bc8ce7a86d7bf2ba3548399e4cc8785e684d1646e7b6` | `e28105e6290a3fee8ae176b6629d6a1c55aec9118d3b5d400359a91a071a83c4` | `472ce39b4e1bd7796e45e2dddab8891f05766fdbb9b33f2149c596fd837b0435` |
| [Torus](../lean_direct/row31_phasetests/Torus.lean) | 143 | `f185b77eca50456bce1ad46f9d52682e1c754e254b3aecdc3d5d8474606e2df6` | `2c34e12e3f480ff961a98a17b1175b1420acbef105219db9f6dc2f27f8514111` | `677b3150d1c5f8132c35c7b6f18dd2ec703f8255f159311dcea067fa84fad19a` |
| [TraceRoots](../lean_direct/row31_phasetests/TraceRoots.lean) | 56 | `71ca1e2fcb3d0d56902e7870748fc55dee59336ec32dc342258c2cd957e70c51` | `dab7a1a4db3872428e9b883739036bf9dee34215d614f1046d7fadd60dae537a` | `bfa3c583cf6ed11670216dd3a1fc17e2fa4b80303948592d348d45daef74d0bf` |

#### Compile logs · SHA-256

All compile logs for the modules above except the following four are empty and have SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`. The new logs use the suffix `.compile.log`. The earlier build used `.log`.

| Module | Compile log SHA-256 |
|---|---|
| `Guard` | `a3c89b594e66deab40049bc1027ea6f60334000f1170aa41ab3ef989a58a2e2a` |
| `Tests` | `c0f51c39e661d12c2891fb1e155bd92fab4e725317c86d5053e59e497070564e` |
| `DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests` | `5612fedf3cdf49bd76c75fc4606d0557e13298e1436fc803bc1ebd9edc0457f3` |
| `DivisionControls` | `362a53cb55c30916c18bcbb79fb598ab79fd85ec170f4ef0662b38f8aea687c2` |

The complete division control output follows.

```text
[true, true, true, true, true, true, true, true]
```

### Audit sources

Each listing uses UTF-8 with a single final LF. The two helpers below are verification inputs only. The driver starts its dependency traversal at the project theorems.

#### Comparison.lean

```lean
import DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests

set_option synthInstance.maxSize 1000

def RunTarget : Prop := Computable₂ Row31.Phase.Encode.run
def CorrectTarget : Prop := Row31.Phase.Correct Row31.Phase.Encode.run
```

#### DivisionControls.lean

```lean
import row31_phasetests.Kernel

open Row31.Hermite Row31.Hermite.Sym

def half : Frac := ⟨.lit 1,.lit 2⟩
def z : Frac := scalar 0
def u : Frac := scalar 1

def matchesCoeffs (xs : Poly) (ys : List (ℤ × ℤ)) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun (a,(n,d)) =>
    let w := fun _ : ℕ => (0 : ℤ)
    a.den.val w != 0 && d != 0 && a.num.val w * d == a.den.val w * n

def testDiv (p q : Poly) (quot rem : List (ℤ × ℤ)) : Bool :=
  let out := divide p q
  matchesCoeffs out.1 quot && matchesCoeffs out.2 rem && out.2.length < q.length

def tests : List Bool :=
  [testDiv [z,z,u,z] [half,u] [(-1,2),(1,1),(0,1)] [(1,4)],
   testDiv [z,z,u] [half,u] [(-1,2),(1,1)] [(1,4)],
   testDiv [half] [half,u] [] [(1,2)],
   testDiv [half,z] [u] [(1,2),(0,1)] [],
   testDiv [] [u] [] [],
   testDiv [z,z,u] [⟨.lit 1,.lit (-2)⟩,u] [(1,2),(1,1)] [(1,4)],
   !(testDiv [z,z,u,z] [half,u] [(-1,2),(1,1),(0,1)] [(0,1)]),
   !(matchesCoeffs [⟨.lit 0,.lit 0⟩] [(0,1)])]
#eval tests
#guard tests.all id
```

#### SprintAudit.lean

```lean
import Lean
import Lean.Replay
open Lean

def must (env : Environment) (n : Name) : IO ConstantInfo := do
  let some ci := env.toKernelEnv.find? n | throw <| IO.userError s!"missing {n}"
  return ci

def checkType (env : Environment) (n : Name) (label : String) (expected : Expr)
    (want : Bool := true) : IO Unit := do
  let ci ← must env n
  unless ci matches .thmInfo _ do throw <| IO.userError s!"not theorem {n}"
  unless ci.levelParams.isEmpty do throw <| IO.userError s!"unexpected levels {n}"
  match Kernel.isDefEq env {} ci.type expected with
  | .ok b =>
    IO.println s!"full defeq {n} vs {label} {b}"
    unless b == want do throw <| IO.userError s!"wrong type {n}"
  | .error _ => throw <| IO.userError s!"kernel comparison failed {n}"

def solver : Name := `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct
def phase : Name := `Row31.phaseTests_proved
def charts : Name := `Row31.fromChartsOnly
def obligations := [`Row31.Hermite.Sym.kernels_proved,`Row31.Phase.Encode.patterns_proved,
  `Row31.Phase.Encode.reflection_proved,`Row31.Phase.Encode.run_computable]
abbrev Decls := Std.HashMap Name ConstantInfo

def closure (env : Environment) (roots : List Name) (initial : Decls := {}) : IO Decls := do
  let mut todo := roots
  let mut seen := initial
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let ci ← must env n
    seen := seen.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := dep :: todo
    if let .inductInfo ind := ci then todo := ind.all ++ todo
  return seen

def inspect (tag : String) (seen : Decls) (ev : Bool) : IO Unit := do
  let mut bad := 0
  let mut axioms := 0
  let mut uns := 0
  let mut part := 0
  let mut banned := 0
  let allowed := [`propext,`Classical.choice,`Quot.sound]
  for (n, ci) in seen do
    if let .axiomInfo _ := ci then
      IO.println s!"{tag} axiom {n}"
      axioms := axioms+1
      unless allowed.contains n do bad := bad+1
    if ci.isUnsafe then uns := uns+1
    if ci.isPartial then part := part+1
    if [`sorryAx,`Lean.ofReduceBool,`Lean.ofReduceNat,`Lean.trustCompiler,
        `SkolemPositivity.statement].contains n then
      IO.println s!"banned {n}"
      banned := banned+1
  IO.println s!"{tag} closure={seen.size} axioms={axioms} custom={bad} unsafe={uns} partial={part} banned={banned}"
  IO.println s!"{tag} solver={seen.contains solver} archiveProof={seen.contains `SkolemPositivity.statement}"
  unless bad + uns + part + banned == 0 && seen.contains solver == ev do
    throw <| IO.userError s!"bad dependencies {tag}"
  for n in phase :: obligations do
    unless seen.contains n do throw <| IO.userError s!"missing proof edge {n}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Comparison}] {} 0 (loadExts := false) (level := .private)
  IO.println s!"Lean {Lean.versionString} imports {env.header.moduleNames.size}"
  unless Lean.versionString == "4.34.1" do throw <| IO.userError "version"
  let archive := `SkolemPositivity.statement
  let tp := (← must env archive).type
  let names := ["ClassFormExists","ClassFormCount","SignThresholdEffective","PositivityStableOrOscillating",
    "PositivityTame","PositivitySimpleDominant","PositivityOrderFive","simpleListDominant","positivitySimple"]
  let atom := fun x => mkConst ("SkolemPositivity.Arithmetic.Roth.Positivity." ++ x).toName
  let literal := fun (xs : List String) =>
    xs.foldr (fun a r => mkApp2 (mkConst `And) (atom a) r) (atom "ultimatePositivitySimple")
  checkType env archive "SkolemPositivity.Statement" (mkConst `SkolemPositivity.Statement)
  checkType env archive "literal ten" (literal names)
  checkType env archive "reversed first nine" (literal names.reverse) false
  for (n,t) in [(`Row31.Hermite.Sym.kernels_proved,`Row31.Hermite.Sym.KernelSpec),
      (`Row31.Phase.Encode.patterns_proved,`Row31.Phase.Encode.PatternSpec),
      (`Row31.Phase.Encode.reflection_proved,`Row31.Phase.Encode.Reflection),
      (`Row31.Phase.Encode.run_computable,`RunTarget),(`Row31.run_correct,`CorrectTarget),
      (phase,`Row31.PhaseTests),(solver,`Row31.EVSpec)] do
    checkType env n t.toString (mkConst t)
  let arrow := fun b => mkForall `charts .default (mkConst `Row31.ArithmeticCharts) b
  checkType env charts "ArithmeticCharts -> Statement" (arrow (mkConst `SkolemPositivity.Statement))
  checkType env charts "ArithmeticCharts -> archive type" (arrow tp)
  checkType env phase "SkolemPositivity.statement" tp false
  checkType env charts "SkolemPositivity.statement" tp false
  checkType env `Row31.phaseTests_of_QE "PhaseTests" (mkConst `Row31.PhaseTests) false
  checkType env `Row31.fromTrusted "ArithmeticCharts -> archive type" (arrow tp) false
  let p ← closure env [phase]
  inspect "phase" p false
  let c ← closure env [charts]
  inspect "charts" c true
  unless p.toList.all (fun e => c.contains e.1) do throw <| IO.userError "phase outside charts"
  let seen ← closure env [`Row31.run_correct] c
  inspect "union" seen true
  (← IO.getStdout).flush
  let rebuilt ← (← mkEmptyEnvironment).toKernelEnv.replay seen
  for n in [phase,charts,`Row31.run_correct,solver] ++ obligations do
    let some ci := rebuilt.find? n | throw <| IO.userError s!"not replayed {n}"
    unless ci.type == (← must env n).type do throw <| IO.userError s!"type changed {n}"
    IO.println s!"replayed {n}"
  if (rebuilt.find? archive).isSome then throw <| IO.userError "archive proof replayed"
  IO.println s!"fresh kernel replay passed {seen.size} declarations"
```

### Claim cards

These proposed cards reference this report in the working tree. The coordinator can assign a commit and proof spans at landing. No ledger or prior family audit was changed. The earlier alignment assessment covered the input reduction. No additional independent family validation is claimed for these proofs.

```claim-json
{"id":"CLM-W23-R31-DISCHARGE-001","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Row 31 · Interpreted fraction division","three_axis":"[theorem | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"Regular dividend and nonempty regular divisor with last stored coefficient one at the valuation. Fuel at least the dividend length.","statement_tex":"divAux_spec preserves regularity and gives the division identity and a shorter remainder. Division.strict proves strict degree. divide_eq identifies both monic outputs.","open_gap_tex":"Closed under the stated invariants.","constants_exact":[],"scope_counterexample":"A padded dividend is allowed. A padded divisor first requires normalization.","next_target":"Reuse the monic results wherever these invariants are available.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_lean4341_row31_phasetests_discharge.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W23-R31-DISCHARGE-002","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Row 31 · Executable Hermite kernel","three_axis":"[theorem | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"The original KernelSpec quantifies over every valuation, nonzero plain input and plain multiplier, with arbitrary continuations.","statement_tex":"Row31.Hermite.Sym.kernels_proved inhabits KernelSpec by Euclidean reduction, trace columns and congruence of the pivot recursion.","open_gap_tex":"No remaining symbolic kernel premise.","constants_exact":[],"scope_counterexample":"A nonzero off-diagonal pivot can survive a zero diagonal. Degeneracy of the form is allowed.","next_target":"Retain the exact squarefree and signature continuations.","requires":["CLM-W23-R31-DISCHARGE-001","CLM-W23-R31-LEAN-003"],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_lean4341_row31_phasetests_discharge.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W23-R31-DISCHARGE-003","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Row 31 · Guarded sentence reflection","three_axis":"[equivalence | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"For every datum satisfying CheckP5.guard and every natural query index.","statement_tex":"Row31.Phase.Encode.patterns_proved proves both directions for each legal shape. Row31.Phase.Encode.reflection_proved identifies sentence truth with query, including the boundary 7A = B when E = 0.","open_gap_tex":"The guard is part of the exact specification.","constants_exact":["7A = B"],"scope_counterexample":"Invalid data bypass the search. The cut query uses a fixed natural threshold.","next_target":"Use the equivalence with the original dispatch.","requires":["CLM-W23-R31-LEAN-001","CLM-W23-R31-LEAN-002"],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_lean4341_row31_phasetests_discharge.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W23-R31-DISCHARGE-004","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Row 31 · Computability of the original Boolean evaluator","three_axis":"[theorem | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"All data and all natural query indices.","statement_tex":"Row31.Phase.Encode.run_computable proves Computable₂ Row31.Phase.Encode.run via natural program numbers, recursion on realizers and canonical encodings.","open_gap_tex":"No complexity estimate.","constants_exact":[],"scope_counterexample":"The realizability claim for internal function arguments ranges over realizing codes. The external inputs all have canonical codes.","next_target":"Reuse the checked closure lemmas for other coded syntax.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_lean4341_row31_phasetests_discharge.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W23-R31-DISCHARGE-005","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Row 31 · PhaseTests without hypotheses","three_axis":"[theorem | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"No premises.","statement_tex":"Row31.phaseTests_proved has exactly type Row31.PhaseTests. The program is computable and satisfies both branch clauses of the unchanged v2 definition.","open_gap_tex":"The arithmetic charts are a separate proposition.","constants_exact":[],"scope_counterexample":"The phase dependency graph reaches neither solve_correct nor the archive theorem.","next_target":"Preserve the phase witness in the chart composition.","requires":["CLM-W23-R31-DISCHARGE-002","CLM-W23-R31-DISCHARGE-003","CLM-W23-R31-DISCHARGE-004","CLM-W23-R31-LEAN-004"],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_lean4341_row31_phasetests_discharge.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W23-R31-DISCHARGE-006","rev":1,"rows":[31],"bin":2,"wall":"W1","title":"Row 31 · Chart-only implication","three_axis":"[implication | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"Row31.ArithmeticCharts and the frozen Tier-1 solver at openai/math@0a7d702b.","statement_tex":"Row31.fromChartsOnly has exactly type Row31.ArithmeticCharts → SkolemPositivity.Statement. Full comparison against the bare archive type returns false.","open_gap_tex":"ArithmeticCharts remains open. No whole-file gate credit.","constants_exact":[],"scope_counterexample":"The full two-premise fromTrusted also fails the one-premise comparison.","next_target":"Construct the seed, requests and response proof for all admissible cuts.","requires":["CLM-W23-R31-DISCHARGE-005","OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct"],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_lean4341_row31_phasetests_discharge.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W23-R31-DISCHARGE-007","rev":1,"rows":[31],"bin":2,"wall":"W1","title":"Row 31 · Exact division controls","three_axis":"[theorem | unchecked | finite_test]","status":"qualified","exec":true,"hypotheses_tex":"The eight fixed Boolean checks in DivisionControls on integer-term fractions.","statement_tex":"All controls returned true, including the remainder 1/4 for a padded square divided by X+1/2.","open_gap_tex":"Finite evidence only.","constants_exact":["1/4","1/2"],"scope_counterexample":"The comparator rejects a wrong remainder and a zero denominator.","next_target":"Use the universal division proof for other inputs.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_lean4341_row31_phasetests_discharge.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

### EE Feedback

The query surfaced `CLM-W23-R31-LEAN-004`, the guard and torsion warnings and Coach #6's relation result, which kept the implementation tied to the exact phase interface.
The fallback reported drift and exceeded the requested pack budget with unrelated hits. Ranking the live `KernelSpec`, `PatternSpec` and `Encode.run` declarations together would help.

### Completion record v2

For the report self-digest only, replace the 64 characters of the report hash in this record with 64 ASCII zeros and hash the complete UTF-8 file including its final LF. The handback gives the literal SHA-256.

```yaml
completion_record:
  proved: >-
    [theorem | kernel_verified | universal] Interpreted monic division preserves nonzero denominators and gives the strict degree bound. The squarefree and inertia algorithms satisfy KernelSpec.
    [equivalence | kernel_verified | universal] PatternSpec and Reflection hold for all guarded inputs and all query indices.
    [theorem | kernel_verified | universal] The original Encode.run is Computable₂ on all inputs. Row31.phaseTests_proved has type Row31.PhaseTests with no premises.
    [implication | kernel_verified | universal] Row31.fromChartsOnly has type Row31.ArithmeticCharts → SkolemPositivity.Statement.
  open_assumptions: >-
    No open phase premise. The archive still requires Row31.ArithmeticCharts through this route.
    [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct].
  hunches: "none"
  refuted: "none"
  do_not_redo: >-
    Preserve the guard, exact unsaturated relations, strict degree and signed boundary. Reject premise removal, archive proof reachability, and an incomplete response on proper closed cuts.
  gate_c_delta: "0/6 kernel anchors, 0/41 kernel files, 0/41 inclusive paper files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "HIGH — one of the two v2 program premises is closed. The arithmetic charts are isolated."
  audit_needed: "Independent review of the new kernel, reflection and computability refinements. The prior alignment review applies to the input reduction."
  next_attack: "Construct the computable seed and total response on admissible cuts needed for Row31.ArithmeticCharts."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_lean4341_row31_phasetests_discharge.md 6fcdc0b10c918566c973fcfd27e724c4b85b08b20a96dbb70a99876430e2cbc8"
    assembly: "attacks/lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests.lean 848930f24c4d06ad65978604cdfcaeb20f4adcd7faafa104f47c2b43cd32e2dd"
    verifier: "inline SprintAudit.lean 60fd0d55986f96f93aaab1b038fd3bc09a48c6d60351b9322167b048eb05350f"
    replay: "inline replay.log 8043c83463c55b3e5c31da93bf643a50468fa1f82cc185f1b35e374450852ddf"
    inbox: "none"
```
