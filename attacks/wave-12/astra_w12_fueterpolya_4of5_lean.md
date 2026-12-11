# Fueter–Pólya joint implication at c0468b7

**Three of the five archive clauses follow in Lean from the named archive premises alone.** A fourth follows given one geometric lemma, `BoundedPencilSections`. The signed bijection exclusion remains open. The pinned 41-file graph still requires **31 generating SCCs**. [Exact archive endpoint](../../statements_only/statements_only/FueterPolyaConjecture.lean#L267-L282) · [Combined theorems](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L505-L535)

| Archive clause | What the kernel verifies |
|---|---|
| `PairingUnique` | Follows from `PolynomialValues.Statement` by #74. [Proof](../lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean#L984-L1007) |
| `NotOntoNat` | Follows from the same premise by #74. [Proof](../lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean#L1004-L1007) |
| `RatInjective (24 + 2 * termsConst)` | Follows from `EffectiveSubspace.Statement` by #78 and the new tower bound, including the archive’s quantified substitution for `A`. [Threshold](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L159-L182) · [Substitution](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L505-L509) |
| `NoRatPairing` | Follows from `BombieriLangConjecture.Statement` given `BoundedPencilSections`, which remains unproved. [Scheme lemma](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L247-L287) · [Deduction](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L314-L346) |
| `NoIntPairing` | Equivalent to #86’s restricted exclusion and also to exclusion after every integral polynomial shear. [Equivalences](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L369-L423) |

## Tower and geometric arguments

With `T₀(a) = a` and `Tₕ₊₁(a) = 2^Tₕ(a)`, Lean selects `subspaceConstant 2 1 0` in `termsConst`, then the index-zero term of the sum in `kappa37`, reaching `kappa41 1 9 1 143 1295`. There `kappa10 = 4^49541 − 1 = 2^99082 − 1` and `kappa16 ≥ T₃(99082)`. The bound `constantZero k ≥ T₅(k)` for positive `k` yields **`termsConst ≥ T₈(99082) > T₆(421)`**. The strict target threshold therefore supplies the weak threshold in #78. The first admissible odd exponent, `25 + 2 * termsConst`, gives an injective power-sum pencil with no generic section. [Constructor trace](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L67-L170) · [Power-sum control](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L348-L362)

The missing geometric lemma concerns an affine plane pencil over ℚ that maps onto ℚ and has uniformly bounded rational fibre sizes. Assuming the archive’s weak Bombieri–Lang assertion for surfaces over ℚ, it asks for a lift of the generic point `Spec ℚ(T)` through that pencil. Lean identifies the lift with `f(u(T),v(T)) = T`. For an injective pencil, specialization outside finitely many poles forces the first coordinate to be identically 0 along the image of the row `x = 0` and identically 1 along the image of `x = 1`. Both images are infinite. A bijection supplies the fibre bound 1. [Scheme dictionary](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L247-L287) · [Specialization and contradiction](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L289-L346)

Lean also proves that a local parameter expression gives `IsRegularOn`, and that properness carries stalkwise regular expressions into every valuation ring containing the constants, including at a closed centre. Constructing the required geometric data and obtaining the generic section remain within the open lemma. Bresciani’s author preprint treats the genus-zero, genus-one and higher-genus cases in §4 and states the no-bijection consequence as Theorem C. The paper gives mathematical evidence for the fourth clause. [Local and proper transfer](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L197-L244) · [Bresciani, §4](https://arxiv.org/html/2101.01090#S4)

## Signed lattice and graph

The change `(x,y) ↦ (x + P(y), y)` is invertible on ℤ² for every `P ∈ ℤ[Y]`. Thus #86’s low-degree collision applies after every such change. This removes an explicit candidate from the linear-shear degree test. The quartic `(X − Y²)² + Y` takes every integer and passes every linear shear. Setting `P = Y²` gives `X² + Y`, and the original quartic already collides at `(1,0)` and `(−1,0)`. Conversely, #86’s folded quartic stays injective through every polynomial shear and misses −1. The joint requirement of injectivity and surjectivity is still decisive. [Integer substitutions](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L379-L431) · [Quartic tests](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L433-L501)

The pinned closure rules force 30 vertices that occur in no rule head and one generator from the isolated `EffectiveMordell` / `MordellPlaneCurves` cycle. These generators reach all 41 files. Adding the proposed whole-file rule *hypothetically* gives 29 forced vertices plus the same cycle and again reaches all 41. The verified conditional theorem leaves the first count at 31. [Rule table and closure calculation](../checks/carbon_audit_w11_p07_p12_check.py#L1513-L1572) · [Exact remaining hypotheses](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L511-L535)

## Gate-B verification

Pin `c0468b74e8d9b8104910eac7bf65b8a9ff6e0ce4`, Lean `4.34.1` at `5045d005`, Mathlib `d13f23b7`. All 41 archive members matched the TAR and the pinned Git blobs byte for byte. TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Candidate SHA-256 `191b6da74422f7bdddfc277c8b59e6c597effea418a3a2e78bd9edfbf4c41c3d`. Replayed object SHA-256 `2e23013ced42d14d9b549d4dff855dee735ed10beede8f393068c0ed3b318be2`.

| Check | Verified result |
|---|---|
| Dependency builds | #74, #78 and #86 each compiled, replayed and passed a full finite-cap audit of 144, 155 and 75 stored declarations respectively. |
| Candidate | Toolkit `compile` and `leanchecker -v` exited 0. Zero candidate errors or warnings. |
| Axioms and dependencies | `Lean.collectAxioms` checked all 83 stored declarations, including 70 theorems. Zero `sorryAx` and zero nonstandard axioms. A traversal of 76,553 transitive constants found zero names ending in lowercase `.statement`. |
| Controls and bounds | All six actual archive placeholders reported `sorryAx`, including transitive `ClassGroupsAndFields.statement`. The candidate uses 800,000 heartbeats. The independent audit replaced the stock toolkit’s unlimited audit option with 1,600,000. |
| Fresh consumer | All 19 examples compiled with warnings treated as errors. Consumer replay exited 0. Checks include the raw scheme diagram, both shear restrictions, the first odd exponent, the three-clause theorem and the conditional whole-file implication. |
| Delivery | The three deliverables returned zero privacy hits. Wiki validation passed across 23 pages and 41 Lean inventory rows with zero broken internal links. |

For a fresh build in import order, run `python3 tools/lean_4341_toolkit.py verify-all attacks/lean_direct --include-untracked --files DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean --out-dir "$FP_BUILD" --timeout 300` with `FP_BUILD` set to a scratch directory. The finite-cap check reruns each generated `AxiomAudit.lean` on the same library path with its audit command set to 1,600,000 heartbeats.
