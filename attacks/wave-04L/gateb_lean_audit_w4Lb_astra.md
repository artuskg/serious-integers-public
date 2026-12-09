# Gate-B audit of five Lean files at `8717a89`

**Verdict.** The four `[lean-direct]` files pass for all 11 advertised target types. `Wave34_Verified_Obstructions.lean` passes as `[lean-helper]` for its 22 arithmetic theorems. Lean accepted the five pinned sources unchanged. All 182 source-named theorems, including 83 private helpers, have standard axiom sets and zero proof dependencies on archived placeholder theorems. The direct results prove implications and a numerical bound. The major arithmetic statements on the left of the implications remain hypotheses.

**Two specification findings matter for reuse.** The toric family theorem admits the same tuple for every parameter. Its proof constructs growing degrees, but its exported type promises only `4 < m`. The star histogram attains the sharp upper bound on the energy of a positive histogram. A separate Lean counterexample refutes the claim that the star is the unique worst *capacity* histogram for PMCD. Both findings concern the interpretation of compiling theorems. [Toric family](../lean_direct/Wave34_Verified_Obstructions.lean#L49-L71) · [Histogram theorems](../lean_direct/Wave34_Verified_Obstructions.lean#L355-L432) · [Prior uniqueness claim](../wave-04/webui_audit_w4_08_carbon.md#L188-L197)

| Work item | Tag | Result supported by the pin |
|---|---|---|
| W4L-02 | `[lean-direct]` | R3 and R5, two complete sharp-to-ordinary archive implications. |
| W4L-b1 | `[lean-direct]` | R1 and R4, two complete archive implications. B34 is the implication between the two clauses of `ErdosSzemeredi.Statement`. |
| W4L-b2 | `[lean-direct]` | R2, the plane clause of R8, `JointStatement`, the six-iterate Fueter–Pólya threshold, and its rational injectivity consequence. |
| W4L-b3 | `[lean-direct]` | B46 for primitive positive `a ≤ b`, `a+b=c`, from `EffectiveSubspace.Statement` alone. The consequent is the specified logarithmic polynomial-abc bound. |
| W4L-b4 | `[lean-helper]` | B57 integer identities, the B41/B54 order calculations, the W4-06 pointwise weighted identity, and the W4-08 positive-bin energy bound and attainment. |

## Source custody and clean compilation

Git object `8717a897edd3f5a7af56fddb20a1f1d1904ce3ee` fixes the audit. Every one of the 41 distinct `.lean` members of `statements_only.tar` matched both its Git blob and working source byte for byte. The tar SHA-256 is `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Hashing the sorted basenames, each followed by NUL and the 32 raw bytes of its source digest, gave `44a829b9583e7d4a994b2bee0cfb81a4cb21f69a9b62fed47f69556b1ddc47bc`. All 14 required modules import only `Mathlib`. Source copies, proof drivers, diagnostics, and object files lived in the requested isolated scratch directory. [Archive inventory](../../wiki/pages/01-lean-forensics-catalog.md#L31-L36)

Lean reported `4.34.1`, `arm64-apple-darwin24.6.0`, release commit `5045d0056413266e57c625dcd7c365b10e377c52`. The executable SHA-256 was `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`. Mathlib's clean source checkout and provisioned dependency lock both identified `d13f23b723b8a846827a245b89c10fc7d3f11612`. I rehashed all 8,908 public `.olean` files listed for the eight dependency packages in the local build manifest, including 8,530 Mathlib modules. All matched their successful build receipts. `Mathlib.olean` had SHA-256 `14aeb8d4c69f45d6d9a29adf04bb5fa23de9a50e1ca7afe3e26316abc69146fe`. The prebuilt dependency packages and pinned Lean distribution supply the compiler environment.

The scratch object directory started empty. `LEAN_PATH` contained that directory and a directory exposing only the eight pinned packages. The archive sources and candidates were copied with their original basenames, then compiled with `lean -t0 -j2 --json --root="$SRC" -o "$LIB/$MODULE.olean" "$SRC/$MODULE.lean"`. Up to three independent modules ran concurrently. The tables give measured wall seconds per process and counts of Lean's structured `error` and `warning` diagnostics. Every successful object was present and hashed. The five candidate hashes also matched the Git objects and working files before compilation. The provider downloads at this commit have different bytes, including the second Szpiro return. These results identify the five integrated sources under `attacks/lean_direct/`. [Audit rules](../../tools/spec_integrity_checklist.md#L28-L40)

### Required archive modules

| Archive module | Exit | Errors | Warnings | Wall s | SHA-256 of archive member, Git blob and scratch source |
|---|---|---|---|---|---|
| [AbcInequalityFields](../../statements_only/statements_only/AbcInequalityFields.lean) | 0 | 0 | 1 | 20.623 | `6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9` |
| [AbcInequalityRelative](../../statements_only/statements_only/AbcInequalityRelative.lean) | 0 | 0 | 1 | 20.655 | `1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185` |
| [EffectiveFaltings](../../statements_only/statements_only/EffectiveFaltings.lean) | 0 | 0 | 1 | 20.617 | `ae802dc4960fcbc48abc505a0fdb9defbc25b37186034dfa04fb6fdc0ddf3d5e` |
| [EffectiveFaltingsCosets](../../statements_only/statements_only/EffectiveFaltingsCosets.lean) | 0 | 0 | 1 | 5.449 | `51fd4eed0ad55569f90d76bbef394f6541ec0a6194cb39dc4c743f999685a3cb` |
| [EffectiveMordell](../../statements_only/statements_only/EffectiveMordell.lean) | 0 | 0 | 1 | 4.320 | `ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a` |
| [EffectiveSubspace](../../statements_only/statements_only/EffectiveSubspace.lean) | 0 | 0 | 1 | 4.139 | `6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7` |
| [ErdosSzemeredi](../../statements_only/statements_only/ErdosSzemeredi.lean) | 0 | 0 | 1 | 4.011 | `2d5088decf56c641885be63a178bd882cf7690d654696a39921437ce50d12384` |
| [FueterPolyaConjecture](../../statements_only/statements_only/FueterPolyaConjecture.lean) | 0 | 0 | 1 | 4.031 | `6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92` |
| [FueterPolyaExplicit](../../statements_only/statements_only/FueterPolyaExplicit.lean) | 0 | 0 | 1 | 3.755 | `86a32ddbafe5c734f6c135d3c512ee8f8b90f5101b6bbc52ee867118e7df6849` |
| [MordellPlaneCurves](../../statements_only/statements_only/MordellPlaneCurves.lean) | 0 | 0 | 1 | 4.036 | `c13055d5ae5ec9e3734edc6b80d12c4aab876976b381642a136bb65ffc3b9b47` |
| [SzpiroConjecture](../../statements_only/statements_only/SzpiroConjecture.lean) | 0 | 0 | 1 | 3.959 | `5b263260bd27c4c5df723b5ad31f7bdfaf741e150e8454b59d168a8b76e0c77d` |
| [SzpiroConjectureSharp](../../statements_only/statements_only/SzpiroConjectureSharp.lean) | 0 | 0 | 1 | 4.127 | `b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9` |
| [UniformMordellCount](../../statements_only/statements_only/UniformMordellCount.lean) | 0 | 0 | 1 | 3.995 | `9bc7b753e1190f9dcc3cfccf39de4b6b8d20393c76bd3db34edeb5b2646d1166` |
| [UniformMordellCountSharp](../../statements_only/statements_only/UniformMordellCountSharp.lean) | 0 | 0 | 1 | 3.978 | `1db181196e4639ca695b149fec110603ae04a3df9f9116caba7b37e355166a19` |

Each archive warning identifies the released `theorem statement : Statement := sorry`. That diagnostic is expected for each of these 14 inputs. Testing whether the five candidates use those declarations is a separate dependency check below.

### Five candidate modules

| Integrated module | Compile exit | Errors | Warnings | Compile wall s | Replay exit / wall s | Source SHA-256 |
|---|---|---|---|---|---|---|
| [DirectArrow_Szpiro_UnifMordell](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean) | 0 | 0 | 0 | 4.204 | 0 / 3.739 | `f9e4e81c05f8e97f0d57b1baa60c4ea086e7194919bb6362321a7c3d33f71e51` |
| [DirectArrow_AbcRel_Erdos_Faltings](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean) | 0 | 0 | 4 | 6.459 | 0 / 18.889 | `4cc26e8eb5c400ccc5c673ba556a8fc9df6bbd7d5931b1ddccf8b1c21ea682f6` |
| [DirectArrow_Mordell_Fueter](../lean_direct/DirectArrow_Mordell_Fueter.lean) | 0 | 0 | 1 | 4.243 | 0 / 3.704 | `5408c15fe07de6a2c99a131d28efe1a240c4526887ad9f1b59fa5967f330fa04` |
| [DirectArrow_Subspace_PolyAbc](../lean_direct/DirectArrow_Subspace_PolyAbc.lean) | 0 | 0 | 72 | 11.442 | 0 / 3.734 | `9b2661d47e3d80e222c4b6e59bddf5a373feecbd7ed5a6645b8731a9f4b23124` |
| [Wave34_Verified_Obstructions](../lean_direct/Wave34_Verified_Obstructions.lean) | 0 | 0 | 7 | 4.679 | 0 / 3.758 | `89cb7acea97e36c24656f1fd7ad99bf86d635025c7cf7cc4699f9a8fd4d622cf` |

Across the five candidates there were 0 errors and 84 warnings. W4L-b1 produced three kinds of tactic-linter messages. W4L-b2 reported the simplifier's exponentiation threshold at exponent 422. W4L-b3 produced 29 unreachable-tactic, 29 unused-tactic, four unused-simp-argument, two sequence-focus, three local-instance-style, four deprecated-attribute, and one class-reducibility warnings. W4L-b4 produced three unused-variable, three sequence-focus, and one deprecated-attribute warnings. The unused B57 `hk` and denominator `hm`, `hd` are discussed below. W4L-02 had zero warnings. None of the 84 was a placeholder warning. [Fueter–Pólya symbolic step](../lean_direct/DirectArrow_Mordell_Fueter.lean#L171-L193) · [Finite-place enumeration](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L289-L317)

As a separate kernel check, the pinned distribution’s `leanchecker -v <module>` replayed each candidate’s serialized declarations against its compiled imports. Each invocation reported the intended module, exited 0 and emitted no standard error. This second check used the same Lean kernel directly on the saved objects.

## Axioms, placeholder dependencies, and exact types

The isolated driver imported the five freshly compiled modules, obtained each module's `constNames` from the Lean environment, and passed every canonical name to Lean's built-in `#print axioms` through `mkCIdent`. This reaches `_private.<module>.0.…` and compiler-generated declarations. It included all 343 declarations, of which 311 have kernel kind `thmInfo`. Independent source enumeration matched every one of the 182 explicit `theorem` declarations to exactly one canonical kernel name and checked visibility. The in-file prints in W4L-b3 cover one theorem and those in W4L-02 omit `W4L02.constant_domination_gen`. The matrix below uses the independent driver. The full source-named transcript appears in the appendix.

| Module | Public theorems | Private theorems | Source theorems | All kernel declarations | ∅ | P | PQ | PCQ |
|---|---|---|---|---|---|---|---|---|
| W4L-02 | 33 | 0 | 33 | 70 | 2 | 2 | 6 | 23 |
| W4L-b1 | 38 | 0 | 38 | 91 | 0 | 0 | 3 | 35 |
| W4L-b2 | 5 | 27 | 32 | 47 | 5 | 3 | 8 | 16 |
| W4L-b3 | 1 | 56 | 57 | 84 | 0 | 0 | 1 | 56 |
| W4L-b4 | 22 | 0 | 22 | 51 | 0 | 5 | 7 | 10 |
| **Total** | 99 | 83 | 182 | 343 | 7 | 10 | 25 | 140 |

`P` means `propext`, `C` means `Classical.choice`, `Q` means `Quot.sound`, and `∅` means the empty axiom set. All 343 candidate declaration results were subsets of `{P,C,Q}`. For each root a second check followed constants in both types and values, including opaque values and generated helpers, throughout the five modules and their 14 archive imports. The walk stopped at the pinned upstream modules, whose import order precedes these sources. It found **zero** archived `*.statement` nodes. The other 27 archive modules were absent from the import graph.

**Positive controls.** All 14 archived `*.statement` endpoints printed `[propext, sorryAx, Classical.choice, Quot.sound]`. A separate scratch theorem `gatePositiveControl : EffectiveSubspace.Statement := EffectiveSubspace.statement` printed the same set. The graph walk on this wrapper found exactly `{EffectiveSubspace.statement}`. This tests both direct axiom detection and transitive detection through an apparently legitimate `Statement` return type. The controls were excluded from all candidate counts. The SHA-256 of the sorted, path-free `name | axioms` transcript for 343 candidates and 15 controls is `c5a52665f3f3e7e541b200480b233d477866708ebf8419aa41e699c622b52f7e`.

**11 exact target types.** Each `example` below compiled against the archived `Statement` or clause names and the independently specified numerical endpoints. B46's right side and the Fueter threshold inequality are new consequences expressed using archive definitions. Their governing types come from the dispatch specifications. A second driver compared each actual declaration's entire kernel type directly with the expected type before applying the constant and obtained 11 definitional-equality passes. This also tests for additional premises. The five unused-name warnings in each signature driver refer to named B46 premises in the dependent function type. [R3/R5 lock](web_ui_prompts/prompt_w4L_02_56pro_szpiro_unifmordell_lean.md#L22-L36) · [R1/B34/R4 lock](web_ui_prompts/prompt_w4L_b1_56pro_abc_erdos_faltings_lean.md#L18-L29) · [Mordell and Fueter lock](web_ui_prompts/prompt_w4L_b2_56pro_mordell_fueter_lean.md#L17-L36) · [B46 lock](web_ui_prompts/prompt_w4L_b3_56pro_subspace_polyabc_lean.md#L14-L23)

```lean
example : SzpiroConjectureSharp.Statement → SzpiroConjecture.Statement :=
  szpiroSharp_implies_szpiro

example : UniformMordellCountSharp.Statement → UniformMordellCount.Statement :=
  uniformMordellSharp_implies_uniformMordell

example : AbcInequalityRelative.Statement → AbcInequalityFields.Statement :=
  abcRelative_implies_abcFields

example : ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets →
    ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms :=
  erdosSzemeredi_threeSets_implies_manyTerms

example : EffectiveFaltingsCosets.Statement → EffectiveFaltings.Statement :=
  effectiveFaltingsCosets_implies_effectiveFaltings

example : EffectiveMordell.Statement → MordellPlaneCurves.Statement :=
  effectiveMordell_implies_mordellPlaneCurves

example : MordellPlaneCurves.Statement → EffectiveMordell.Arithmetic.CurveHeights.Plane :=
  mordellPlaneCurves_implies_effectiveMordell_plane

example : EffectiveMordell.Statement → EffectiveMordell.JointStatement :=
  effectiveMordell_implies_jointStatement

example : (fun x : ℕ => 2 ^ x)^[6] 421 ≤
    24 + 2 * FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst :=
  fueterPolya_termsConst_ge_tower6_421

example : FueterPolyaExplicit.Statement →
    FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective
      (24 + 2 * FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst) :=
  fueterPolyaExplicit_implies_ratInjective

example : ∀ (h : EffectiveSubspace.Statement) (a b c : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hcop : Nat.Coprime a b) (heq : a + b = c),
    Real.log (b : ℝ) ≤ max 144
      ((EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound 2 3 1 0 : ℝ) *
        (1 + Real.log (∏ p ∈ (a * b * c).primeFactors, (p : ℝ)))) :=
  effectiveSubspace_implies_polyAbc
```

## Direct mathematical alignment

### W4L-02 · R3 and R5

**R3.** The target has three conjuncts. For `OverField` the proof uses the sharp source at its actual explicit constant, transports the minimal discriminant and tame conductor, and proves that the sharp additive constant is at most the target tower constant for every degree and precision. For `ConstantComputable` it independently constructs a primitive-recursive iteration of doubling and exponentiation, then obtains `Computable₂` for the target function. For `OverRationals` it transports the conductor through the Kodaira-symbol map, the Ogg value sets and the exponent, identifies `sizeRoot` and the integer constant, and selects the coefficient bound. The sharp source's additional Faltings-height and Tamagawa estimates do no work in the target. The scratch driver also checked the opposite Kodaira round trip by cases over every constructor. [Source archive](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L237-L253) · [Target archive](../../statements_only/statements_only/SzpiroConjecture.lean#L175-L193) · [Local invariants](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L13-L83) · [Domination, computability, and assembly](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L115-L193)

**R5.** Both transports retain the scheme, morphism and smoothness, properness and geometric integrality fields. The genus and the `ENat.card` of the original rational-point type survive the transport. The proof uses the source `Count` clause on curves of genus at least two and proves `ack 11 (b+5) ≤ degreeBound b` for every natural `b` via 16 target jumps. Taking `b = genus + finrank` gives the full archived point bound. The additional sharp `Model` clause is surplus for this implication. [Source archive](../../statements_only/statements_only/UniformMordellCountSharp.lean#L107-L116) · [Target archive](../../statements_only/statements_only/UniformMordellCount.lean#L58-L73) · [Transports and final proof](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L195-L250)

### W4L-b1 · R1, B34, and R4

**R1.** Specializing the relative fixed-degree inequality to base field `ℚ` gives the sharp fixed-degree conjunct because `log |discr ℚ| = 0` and `[ℚ:ℚ] = 1`. The weaker all-degrees constant then follows by exponent monotonicity using `1 ≤ d`. The source slope-one conjunct gives the bounded-degree target after enlarging the coefficient of the nonnegative normalized log discriminant. The proof reconstructs all three target conjuncts. The condition `finrank ℚ F = d` forces `d > 0`. A scratch proof also ruled out both `finrank ℚ F = 0` and `finrank ℚ F ≤ 0` for every number field. Thus the degree-zero branch in R1 and B34 has no field instance under the original hypotheses. [Relative definition](../../statements_only/statements_only/AbcInequalityRelative.lean#L25-L36) · [Three target clauses](../../statements_only/statements_only/AbcInequalityFields.lean#L55-L87) · [Proof](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L27-L86)

**B34.** The input `ThreeSets` forbids zero in its first and third sets. The target `ManyTerms` permits zero in any nonempty `A`. Put `B = A.erase 0`, `m = #B` and `l = h−1` for `h ≥ 2`. The proof compares the nine-level towers at `p+1 = l²(n+1)`. In the small branch `m < T`, `#A ≤ m+1 ≤ T` and the target constant absorbs `T^h`. This includes `A={0}`. In the large branch `B` is nonempty, `0 ∉ B` and `0 ∉ prods j B`. A pigeonhole argument selects *separate* slow-growth indices for sums and products and applies `ThreeSets` at the common `N=m^l`. Inclusion transports both cardinalities back to `A` and the tower absorbs the `2^h` loss from erasing zero. The scratch driver checked the erasures of `{0}` and `{0,1}` and instantiated the actual conclusion over `ℚ`, `d=1`, for every `A` containing zero. [Archived quantifiers](../../statements_only/statements_only/ErdosSzemeredi.lean#L43-L63) · [Small and large branches](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L327-L417) · [Application and transport](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L449-L496)

**R4.** The two copies of `AbelianVariety` and `Charts` have explicit fieldwise transports and round trips. Coordinates, homogeneity, coefficient height, addition laws and off-coset conditions survive. The output chooses `a = jump^[5] vojtaConst`, uses source computability at `j=5`, the off-coset result with precisely that bound, and `12+5=17` for the target Ackermann comparison. The separate `AdditionLawsExist` obligation also follows from the source. This is the full target conjunction with its original quantifiers. [Coset source](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L412-L429) · [Faltings target](../../statements_only/statements_only/EffectiveFaltings.lean#L95-L122) · [Transports and witness](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L91-L157)

### W4L-b2 · R2, the plane converse, JointStatement, and Fueter–Pólya

**R2 and the Diophantine part of R8.** The two `HasLargeHeight` predicates compare by `rfl`. R2 takes `Plane` at the actual field degree, applies the coordinatewise estimate to `![x,y]`, and takes its maximum. The converse reconstructs `P` from `P 0` and `P 1`, specializes the maximum estimate, and preserves both the exact degree and each coordinate bound. The R8 consequent covers `EffectiveMordell.Arithmetic.CurveHeights.Plane` only. Full `EffectiveMordell.Statement` also requires `SmoothCurve.PlaneGenus`, the valuation-genus to smooth-model equivalence. For `JointStatement` the forward proof explicitly uses that equivalence in the `HasModel → HasLargeHeight` direction before applying the plane bound. [Plane estimate](../../statements_only/statements_only/MordellPlaneCurves.lean#L45-L70) · [PlaneGenus, HasModel and JointStatement](../../statements_only/statements_only/EffectiveMordell.lean#L101-L121) · [Three transport proofs](../lean_direct/DirectArrow_Mordell_Fueter.lean#L10-L47)

**B35/B66.** Write `T₀(x)=x`, `Tⱼ₊₁(x)=2^(Tⱼ(x))`. The public numerical theorem has right side `24 + 2 * termsConst`. The private `terms_large` proves the stronger `T₆(421) ≤ termsConst` itself. The scratch driver checked that stronger statement against fully qualified archive `termsConst` using the actual private theorem and its iterate equality. The proof derives `2^421 ≤ kappa10 1 9 143`, carries it through `kappa22`, `blockSize`, `constantZero` and `kappa41`, and uses the `j=0` summand of `kappa37`. At `kappa38` the specialized arguments are `11,1295`. The first summand `subspaceConstant 2 1 0` then suffices for the released sum of two bounds. No numerical evaluation of the final tower or oracle for its size is assumed. The two-sided nine-level estimate in the prior B66 analysis remains a separate result. [Archive constants](../../statements_only/statements_only/FueterPolyaConjecture.lean#L251-L265) · [Large seed](../lean_direct/DirectArrow_Mordell_Fueter.lean#L170-L193) · [Propagation to the raw constant](../lean_direct/DirectArrow_Mordell_Fueter.lean#L210-L294) · [Stronger B66 claim](../../wiki/pages/10-verified-building-blocks.md#L455-L457)

The final arrow uses `Odd n` and strict `24 + 2 * termsConst < n` to meet the explicit source's non-strict `T₆(421) ≤ n`. It gives injectivity of `(x,y) ↦ x^n + 3y^n` on `ℚ × ℚ` at the rational injectivity clause. The integer pairing assertions and `NoRatPairing` need additional proofs. In scratch, `2N+1` witnesses an admissible odd exponent above every finite threshold. At exponent one the distinct pairs `(3,0)` and `(0,1)` collide. [Explicit source](../../statements_only/statements_only/FueterPolyaExplicit.lean#L9-L19) · [Rational clause](../../statements_only/statements_only/FueterPolyaConjecture.lean#L37-L40) · [Packaging](../../statements_only/statements_only/FueterPolyaConjecture.lean#L267-L282) · [Exact transfer](../lean_direct/DirectArrow_Mordell_Fueter.lean#L296-L304)

### W4L-b3 · B46

**The implication is unconditional as an arrow.** Its sole conjectural argument is `h : EffectiveSubspace.Statement`. The remaining binders specify a positive primitive triple with `a ≤ b` and `a+b=c`. There is no extra bridge for heights, frame independence, place normalization, radical support, or the exceptional normal. The archived `Statement` itself supplies the nonzero small normal only after the strict height threshold and local product inequality are satisfied. [Archive definitions and exact hypothesis](../../statements_only/statements_only/EffectiveSubspace.lean#L20-L75) · [Full exported theorem](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L714-L771)

The proof works over `ℚ` with forms `X,Y,X+Y` and primitive vector `(a,b)`. It proves injectivity of the rational place-to-prime map, detects support by `v(m)<1`, bounds the sum of log norms by `log rad(abc)`, and uses the product formula. Only the inequality on the support sum is needed. Coprimality gives finite norm one. The archimedean product is `a/b`, the finite product is `1/(abc)`, and hence the left side is `1/(b²c) ≤ b⁻³`. The list height is zero. Every nonzero orthogonal normal is a nonzero rational multiple of `(-b,a)` and has height `log b`. Specializing `(r,R,n,K)=(2,3,0,ℚ)` bounds that height by `4²·3²=144` if the threshold is exceeded. This yields the displayed maximum. The local `irreducible` attribute keeps the giant constant symbolic during elaboration. [Place support](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L269-L379) · [Heights and frames](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L441-L608) · [Product and nonzero normal](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L621-L708)

Scratch Lean also checked `singleBound 2 3 1 0 = 2^(96^76 · 2^14)`, using the equality of the exponents without expanding the outer power. At `(1,1,2)` the zero vector is orthogonal and the vector `(-1,1)` is genuinely nonzero and orthogonal. Dropping coprimality changes the content decisively. For every real `C`, Lean constructed `b=2^(n+1)>1` with `log b>C`, `¬Coprime b b`, and `(b*b*(b+b)).primeFactors={2}`. Thus a fixed radical cannot give this bound on all unprimitive triples. The kernel target is the weak logarithmic polynomial bound on `b`. The all-fields sharp abc statement, and its family of slopes approaching one, lie outside this target. [B46 prose and arithmetic range](../../wiki/pages/10-verified-building-blocks.md#L334-L336)

## W4L-b4 · Every theorem and Layer-2 witness

The file imports `Mathlib` and defines a concrete subring and two local weight functions. The following tables cover all 22 named theorems in their original order. A witness can serve several conclusions. Two of the named negative witnesses are exact aliases, so they supply no extra independent examples. [Dispatch specifications](web_ui_prompts/prompt_w4L_b4_56pro_wave34_obstructions_lean.md#L12-L55)

#### B57 · Toric degree

| Theorem in `Wave34` | Checked scope and witness |
|---|---|
| [toric_modular_degree_eq](../lean_direct/Wave34_Verified_Obstructions.lean#L10) | From the two adjointness equations and exact divisibility it proves the quotient and both product identities. Under the other hypotheses, scratch Lean proved the quotient identity equivalent to the first equation. The argument is cancellation algebra and does not use `0 < k`. |
| [toric_optimal_degree_eq](../lean_direct/Wave34_Verified_Obstructions.lean#L36) | Specializing `q=1` gives `m*g²=c*u`, divisibility by `g²`, and an exact natural quotient. Relating `q=1` to geometric optimality requires a separate theorem. |
| [toric_exists_nontrivial_satisfier](../lean_direct/Wave34_Verified_Obstructions.lean#L49) | The tuple `(m,c,u,g,k,q)=(4,8,8,4,2,1)` satisfies both premises and the optimal equality. Its numbers agree with the level-42, prime-2 fixture. The Lean type quantifies six naturals. |
| [toric_family_exists_nontrivial_satisfier](../lean_direct/Wave34_Verified_Obstructions.lean#L55) | For every `t≥1` a tuple has `m>4,g>1,q=1` and the required equations. The proof chooses `m=2(t+2),u=4(t+2)`. The conclusion omits `t`. The fixed tuple `(6,8,12,4,2,1)` satisfies the entire exported type for every `t`. A separate scratch theorem required `m>t` and verified the growing construction. |
| [toric_exists_counterexample_without_optimality](../lean_direct/Wave34_Verified_Obstructions.lean#L63) | The tuple `(8,4,8,4,2,2)` keeps both adjointness equations and divisibility. It gives `m*g²=128` and `c*u=32`, falsifying the optimal formula. |
| [toric_exists_counterexample_without_key_hyp](../lean_direct/Wave34_Verified_Obstructions.lean#L68) | The tuple `(5,8,8,4,2,1)` keeps the second equation and optimality, fails the first equation, and gives `5≠4` for the quotient formula. This tests a different premise. |

With `m=u=0,c=g=4,k=q=2`, all general premises hold and the optimal numerical equality holds despite `q≠1`. With `(1,4,1,2,2,1)` both adjointness equations hold and only `g∣u` fails among the general hypotheses. The truncated quotient is zero while both product identities survive. Scratch Lean checked both tuples. For the geometric B57, positivity of the monodromy norm, identification of the degree and component order, functorial adjointness and the pushforward-index theorem require the geometric argument. [B57 derivation](../wave-03/fable_unified_breakthrough.md#L173-L190) · [Optimality analysis](../wave-03/audit_fable_unified_astra.md#L126-L136) · [Numerical fixture](../wave-03/audit_fable_unified_astra.md#L147-L152)

#### B41/B54 · Gluing order and bounded coordinates

| Theorem in `Wave34` | Checked scope and witness |
|---|---|
| [gluingOrder_idempotent_denom](../lean_direct/Wave34_Verified_Obstructions.lean#L104) | Order membership of `(d,0)` gives `m∣d`. Unfolding membership and casting shows an equivalence for all natural `m,d`. Both `2≤m` and `0<d` are redundant for divisibility. |
| [gluingOrder_denom_attained](../lean_direct/Wave34_Verified_Obstructions.lean#L110) | `(m,0)` belongs to `T_m`, and each positive `d` with `(d,0)∈T_m` satisfies `m≤d`. This determines the least positive multiple of the coordinate projector for `m≥2`. Scratch `m=2,d=0` breaks minimality if positivity of the candidate denominator is dropped. |
| [gluingOrder_no_nontrivial_idempotent](../lean_direct/Wave34_Verified_Obstructions.lean#L118) | Each coordinate idempotent in ℤ is zero or one. Congruence modulo `m≥2` excludes both mixed pairs. The conclusion covers every idempotent of this order. |
| [rankTwo_sturm_purity_bound](../lean_direct/Wave34_Verified_Obstructions.lean#L144) | A single off-diagonal pair of integers of absolute values at most `M` in `T_m` implies `m≤2M` by divisibility of the nonzero difference. The scratch pair `(3,−3)∈T₆` attains the factor two. |
| [gluingOrder_exists_nontrivial_satisfier](../lean_direct/Wave34_Verified_Obstructions.lean#L166) | At `m=M=7`, `(7,0)` is bounded and off-diagonal, and `(1,1)` belongs to the same order. Scratch verified that no integer multiple of `(7,0)` alone equals `(1,1)`. |
| [gluingOrder_exists_counterexample_without_bound](../lean_direct/Wave34_Verified_Obstructions.lean#L173) | At `m=1` the mixed idempotent `(1,0)` lies in the order. For every `m>2` the diagonal `(1,1)` has both coordinates bounded by one and falsifies `m≤2` if unequal coordinates are omitted. |
| [gluingOrder_exists_counterexample_without_key_hyp](../lean_direct/Wave34_Verified_Obstructions.lean#L186) | At `m=2,d=1` membership and divisibility both fail. For `(7,0)∈T₇` with proposed `M=1`, the first coordinate exceeds the budget and `7≤2` fails. These test two different premises. |

The file constructs the subring of ℤ×ℤ defined by `m∣a−b`, including closure under addition, negation and multiplication. The denominator comparison on the coordinate ray is definitional. Attainment, classification of idempotents, and the off-diagonal size bound add content. Applying B54 to a Hecke order requires a spanning theorem below a Sturm bound, an off-diagonal generator and a quantitative Weil bound for its eigenvalues. Identifying this order with an endomorphism ring, a principally polarized Jacobian or a multiplier order at a specified level requires separate geometry. [Subring definition](../lean_direct/Wave34_Verified_Obstructions.lean#L77-L102) · [Fixed-rank Hecke argument](../wave-03/fable_unified_breakthrough.md#L142-L151) · [Geometric realization](../wave-03/webui_audit_w3_02_04_carbon.md#L141-L154)

#### W4-06 · Local radical and discriminant

| Theorem in `Wave34` | Checked scope and witness |
|---|---|
| [tame_radical_disc_conservation](../lean_direct/Wave34_Verified_Obstructions.lean#L207) | For every place index `v`, it proves `base≤cover`, both exact excess formulas, and an equality criterion for `0<L v`. At a marked place equality means every wild excess vanishes. Outside the marked set it also requires every `e=1`. Positive degree and the degree sum force inhabited fibers, as independently proved in scratch. |
| [tame_conservation_exists_nontrivial_satisfier](../lean_direct/Wave34_Verified_Obstructions.lean#L311) | Two places, two entries in each fiber, `D=6`, `e=(2,4)`, `f=(1,1)`, `L=1`, `δ=0`, marked set `{0}`. Both sides at place zero equal one despite ramification. At place one the same witness has excess `2/3`, checked in scratch. It witnesses local equality at the marked place. |
| [tame_conservation_exists_counterexample_without_nonneg_wild](../lean_direct/Wave34_Verified_Obstructions.lean#L328) | Keep the positive indices and degree and use `δ=−1` everywhere. At the marked place the cover is `2/3` and the base is one. Removing nonnegativity genuinely allows the inequality to reverse. |
| [tame_conservation_exists_counterexample_without_key_hyp](../lean_direct/Wave34_Verified_Obstructions.lean#L343) | Exact alias of the preceding witness, retaining positive weights and the degree-six sum. |

The marked excess is `Σ δ f L / D`. The unmarked excess is `Σ (e−1+δ) f L / D`. Zero weight collapses both terms even with positive wild excess and ramification off the marked set. The equality criterion therefore carries `0<L v`. Scratch also checked a strict marked excess `1/2` with `e=f=D=L=1, δ=1/2`, and a reversed inequality when the degree sum fails at `D=2,e=f=1`. Fractional excess satisfies the formal hypothesis, whereas an actual different exponent minus `e−1` is integral. A separate two-place example with `e=(1,1), f=(3,3)` at the unmarked place gives equality at both places. Passing to `R_K(y)+d_K` requires a field extension, support correspondence, norm weights, the different and discriminant tower formulas, summation and normalization by absolute degree. [Typed local terms](../lean_direct/Wave34_Verified_Obstructions.lean#L195-L220) · [Number-field proof](../wave-04/webui_audit_w4_05_06_carbon.md#L150-L172)

#### W4-08 · Histogram energy

| Theorem in `Wave34` | Checked scope and witness |
|---|---|
| [star_histogram_energy_le](../lean_direct/Wave34_Verified_Obstructions.lean#L355) | For `s≥1` and positive natural bins, `Σhᵢ²≤s−1+(Σhᵢ−s+1)²`. Shifting by one reduces this to `Σuᵢ²≤(Σuᵢ)²`. Scratch `(2,2)` has mass four and strict inequality `8<10`. |
| [star_histogram_attains_equality](../lean_direct/Wave34_Verified_Obstructions.lean#L384) | For every `1≤s≤t`, a histogram with first bin `t−s+1` and all others one has the required mass and exact energy. At `s=2,t=3`, the reversed histogram `(1,2)` attains the same value, so no distinguished index is forced. |
| [star_histogram_exists_nontrivial_satisfier](../lean_direct/Wave34_Verified_Obstructions.lean#L416) | The unequal positive bins `(2,1)` have mass three and energy five. They instantiate positivity and sharpness. |
| [star_histogram_counterexample_without_pos](../lean_direct/Wave34_Verified_Obstructions.lean#L424) | With the same two indices and mass, `(0,3)` has energy nine, strictly greater than five. The universal bound needs bin positivity. |
| [star_histogram_exists_counterexample_without_key_hyp](../lean_direct/Wave34_Verified_Obstructions.lean#L429) | Exact alias of the zero-bin example. The separate `s≤t` hypothesis in the existence theorem is necessary for positive-bin attainment. |

These are extrema of the energy of a single positive histogram of prescribed mass. Actual PMCD fixes capacities `fᵢ`, minimizes over retained `0≤xᵢ≤fᵢ` of prescribed total mass, and can then maximize that minimum over capacity histograms. Scratch verified that capacities `(2,2)` at retained mass four force energy eight, even though the unrestricted star energy is ten. The capacity optimizer, the pruning and density conditions for a sum or product map, and the precision-shift implication with archived `ThreeSets` require separate arguments. [Capacity minimization](../wave-04/webui_audit_w4_08_carbon.md#L188-L197)

### Counterexample to unique worst PMCD capacities

The source W4-08 prose asserts *attainment* of the maximum over capacities by a star. The subsequent audit adds *uniqueness*. For two positive capacities `a+b=5` and retained mass three, every feasible allocation has energy at least five. If `a≥2`, select `(2,1)`. Otherwise `a=1`, `b=4` and `(1,2)` works. Both allocations cost five. Consequently **every** positive two-bin capacity vector of total five has minimum retained energy five. The star `(4,1)` and the nonstar `(3,2)` are distinct even up to permutation, and both are worst cases. This refutes the uniqueness assertion for `t>s` while preserving the value and star attainment. The five integrated histogram theorems are consistent with this counterexample. *Original extremal statement* *(private archive)* · [Location of the extra word](../wave-04/webui_audit_w4_08_carbon.md#L190-L193)

The following scratch certificate compiled from an import of the unchanged helper. Its axiom set is `{P,C,Q}`.

```lean
theorem minEnergyFive (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hM : a+b=5) :
    (∃ x y : ℕ, x ≤ a ∧ y ≤ b ∧ x+y=3 ∧ x^2+y^2=5) ∧
    (∀ x y : ℕ, x ≤ a → y ≤ b → x+y=3 → 5 ≤ x^2+y^2) := by
  constructor
  · by_cases h : 2 ≤ a
    · exact ⟨2,1,h,hb,rfl,rfl⟩
    · exact ⟨1,2,ha,by omega,rfl,rfl⟩
  · intro x y _ _ h
    have hx : x ≤ 3 := by omega
    have hy : y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> norm_num at *
```

### Layer-2 and promotion decision

The four subject areas all contain concrete positive and negative data. Their coverage is by hypothesis. For example the toric negative tuples falsify two different assertions, and the gluing negative tuples test membership, the modulus, unequal coordinates and coordinate bounds. The published conservation example tests equality at one marked place. The histogram's `(0,3)` tests the positivity premise of the universal upper bound. There is no separate in-file counterexample for the distinct *existence* conclusion after dropping `s≤t`. The scratch proof at `(s,t)=(2,1)` supplies that check. The paired witness names should be attributed at this granularity. [Conservation witnesses](../lean_direct/Wave34_Verified_Obstructions.lean#L309-L349) · [Histogram witnesses](../lean_direct/Wave34_Verified_Obstructions.lean#L384-L432)

The four direct files introduce proof-level arithmetic functions, finite sets, vectors or transports and target archive predicates or fully stated consequences. Their dependencies and endpoint types pass the post-compile tests. The helper earns `[lean-helper]` for its exact finite or numerical statements. Identifying its variables with modular or number-field invariants, or with selected edges in a sum-product problem, requires the additional mathematical inputs detailed above. This is Astra's Gate-B result for the integrated commit. The protocol assigns separate roles to Carbon and Fable. Independent pre-dispatch stub certification or sign-off from those roles is a separate provenance question. [Specification protocol](../../tools/spec_integrity_checklist.md#L21-L40) · [Wiki tag rules](../../wiki/PROTOCOL.md)

## Reproduction record

The designated scratch directory retains the byte-identical `src/` inputs, `lib/` output objects, `custody.json`, `inventory.json`, the path-free `axioms-normalized.txt`, and per-module diagnostic and timing records under `logs/`. `audit.py` uses successful object hashes to resume the same run. `verify_cache.py` checks the pinned package manifest. `recheck.py` replays the five integrated objects. A fresh run starts in an empty object directory, builds the 14 archive modules followed by the five candidates, then runs the drivers below against those objects. The first iterations of two newly written scratch attack drivers are kept separately. The results below are from the successful versions.

| Scratch driver | Checks | Exit | Errors | Warnings | Wall s | Source SHA-256 |
|---|---|---|---|---|---|---|
| `AllAxioms.lean` | 343 declaration prints, 15 controls, and graph checks | 0 | 0 | 0 | 7.490 | `69d372357e7b364edfea8a74f07c59293d618d1df8e5cea55a3b91ba674b8f8b` |
| `ExactTypes.lean` | 11 independent example assignments | 0 | 0 | 5 | 3.899 | `9ed3079c48355ab342e32471ac7f3e76cf85f98807d8e80fdb581ff37a2715ef` |
| `RawTypes.lean` | 11 comparisons against raw declaration types | 0 | 0 | 5 | 24.735 | `c7574d7e08ebd0991406218981d1becafc185525224b82a9bb7f8132f98559b3` |
| `DirectAttacks.lean` | 10 boundary checks and one symbolic formula lemma | 0 | 0 | 0 | 26.286 | `3620893c4a3105d0eaff29b4436abd0511949f82ca150b1e534fb724056da655` |
| `ObstructionAttacks.lean` | 14 boundary checks and the PMCD minimum certificate | 0 | 0 | 0 | 26.317 | `22f519a6047bd314cc24cf308aed26e59b2800f52f1b2431f7938fd755243f4a` |
| `SharpEdges.lean` | 6 further equivalence, degeneracy, and witness checks | 0 | 0 | 1 | 24.555 | `1d72f2a77056e6e0e1f567595fdab302f56507d0813055422f39ea8385a1d245` |

## Appendix · Axiom result for every source-named theorem

The source links give the declaration line at the audited pin. Private names are written in their source namespace. Lean added the private module prefix recorded by the driver. The axiom-set abbreviations have the meanings given above. The per-file counts include all theorems regardless of whether their proofs are used by an exported target.

### W4L-02 · 33 theorems

| Line | Theorem | Visibility | Axioms |
|---|---|---|---|
| [13](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L13) | `W4L02.tower_eq` | public | P |
| [19](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L19) | `W4L02.integerConstant_eq` | public | P |
| [23](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L23) | `W4L02.minimal_eq` | public | PCQ |
| [24](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L24) | `W4L02.sizeRoot_eq` | public | PCQ |
| [25](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L25) | `W4L02.minDisc_eq` | public | PCQ |
| [27](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L27) | `W4L02.tameCond_eq` | public | PCQ |
| [48](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L48) | `W4L02.kodaira_roundtrip` | public | ∅ |
| [49](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L49) | `W4L02.component_eq` | public | ∅ |
| [51](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L51) | `W4L02.tate_eq` | public | PCQ |
| [62](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L62) | `W4L02.ogg_eq` | public | PCQ |
| [74](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L74) | `W4L02.conductorExponent_eq` | public | PCQ |
| [78](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L78) | `W4L02.conductor_eq` | public | PCQ |
| [85](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L85) | `W4L02.two_pow_mono` | public | PCQ |
| [87](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L87) | `W4L02.self_le_two_pow` | public | PQ |
| [94](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L94) | `W4L02.square_le_two_pow` | public | PCQ |
| [101](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L101) | `W4L02.factorial_le_fixed_pow` | public | PQ |
| [109](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L109) | `W4L02.tower_step` | public | PQ |
| [112](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L112) | `W4L02.tower_height_mono` | public | PCQ |
| [115](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L115) | `W4L02.constant_domination_gen` | public | PCQ |
| [146](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L146) | `W4L02.constant_domination` | public | PCQ |
| [152](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L152) | `W4L02.overField_arrow` | public | PCQ |
| [158](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L158) | `W4L02.overRationals_arrow` | public | PCQ |
| [164](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L164) | `W4L02.constantComputable_candidate` | public | PCQ |
| [199](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L199) | `W4L02.curve_roundtrip_target` | public | PCQ |
| [201](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L201) | `W4L02.curve_roundtrip_sharp` | public | PCQ |
| [205](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L205) | `W4L02.genus_eq` | public | PCQ |
| [209](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L209) | `W4L02.point_card_eq` | public | PCQ |
| [211](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L211) | `W4L02.iterate_inflationary` | public | PQ |
| [215](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L215) | `W4L02.jump_dominates` | public | PQ |
| [226](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L226) | `W4L02.jump_chain` | public | PQ |
| [232](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L232) | `W4L02.degree_domination` | public | PCQ |
| [240](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L240) | `szpiroSharp_implies_szpiro` | public | PCQ |
| [244](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L244) | `uniformMordellSharp_implies_uniformMordell` | public | PCQ |

### W4L-b1 · 38 theorems

| Line | Theorem | Visibility | Axioms |
|---|---|---|---|
| [16](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L16) | `DirectBundle.pow_mono_exp` | public | PCQ |
| [19](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L19) | `DirectBundle.self_le_two_pow` | public | PQ |
| [27](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L27) | `DirectBundle.rat_log_discr` | public | PCQ |
| [33](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L33) | `DirectBundle.discr_log_nonneg` | public | PCQ |
| [38](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L38) | `DirectBundle.abc_fixed` | public | PCQ |
| [48](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L48) | `DirectBundle.abc_constants` | public | PCQ |
| [57](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L57) | `DirectBundle.slope_constants` | public | PCQ |
| [67](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L67) | `abcRelative_implies_abcFields` | public | PCQ |
| [97](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L97) | `DirectBundle.FC.roundF` | public | PCQ |
| [98](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L98) | `DirectBundle.FC.roundC` | public | PCQ |
| [106](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L106) | `DirectBundle.FC.charts_roundF` | public | PCQ |
| [110](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L110) | `DirectBundle.FC.charts_roundC` | public | PCQ |
| [114](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L114) | `DirectBundle.FC.coordinates_transport` | public | PCQ |
| [120](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L120) | `DirectBundle.FC.law_transport` | public | PCQ |
| [126](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L126) | `DirectBundle.FC.homogeneous_transport` | public | PCQ |
| [131](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L131) | `DirectBundle.FC.coeffHeight_transport` | public | PCQ |
| [136](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L136) | `DirectBundle.FC.off_transport` | public | PCQ |
| [142](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L142) | `DirectBundle.FC.laws_transport` | public | PCQ |
| [149](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L149) | `effectiveFaltingsCosets_implies_effectiveFaltings` | public | PCQ |
| [164](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L164) | `DirectBundle.ES.tower_mono` | public | PCQ |
| [171](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L171) | `DirectBundle.ES.tower_ge` | public | PQ |
| [176](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L176) | `DirectBundle.ES.tower_square` | public | PCQ |
| [196](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L196) | `DirectBundle.ES.twice_le_two_pow` | public | PQ |
| [205](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L205) | `DirectBundle.ES.tower_budget_arith` | public | PCQ |
| [216](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L216) | `DirectBundle.ES.tower_budget` | public | PCQ |
| [230](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L230) | `DirectBundle.ES.sums_step` | public | PCQ |
| [243](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L243) | `DirectBundle.ES.prods_step` | public | PCQ |
| [256](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L256) | `DirectBundle.ES.sums_one` | public | PCQ |
| [262](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L262) | `DirectBundle.ES.prods_one` | public | PCQ |
| [268](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L268) | `DirectBundle.ES.sums_card` | public | PCQ |
| [273](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L273) | `DirectBundle.ES.prods_card` | public | PCQ |
| [278](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L278) | `DirectBundle.ES.sums_nonempty` | public | PCQ |
| [283](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L283) | `DirectBundle.ES.prods_nonempty` | public | PCQ |
| [288](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L288) | `DirectBundle.ES.prods_nonzero` | public | PCQ |
| [293](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L293) | `DirectBundle.ES.sums_mono` | public | PCQ |
| [298](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L298) | `DirectBundle.ES.prods_mono` | public | PCQ |
| [303](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L303) | `DirectBundle.ES.growth_pigeonhole` | public | PCQ |
| [327](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L327) | `erdosSzemeredi_threeSets_implies_manyTerms` | public | PCQ |

### W4L-b2 · 32 theorems

| Line | Theorem | Visibility | Axioms |
|---|---|---|---|
| [10](../lean_direct/DirectArrow_Mordell_Fueter.lean#L10) | `plane_height_eq` | private | PCQ |
| [14](../lean_direct/DirectArrow_Mordell_Fueter.lean#L14) | `effectiveMordell_implies_mordellPlaneCurves` | public | PCQ |
| [25](../lean_direct/DirectArrow_Mordell_Fueter.lean#L25) | `mordellPlaneCurves_implies_effectiveMordell_plane` | public | PCQ |
| [41](../lean_direct/DirectArrow_Mordell_Fueter.lean#L41) | `effectiveMordell_implies_jointStatement` | public | PCQ |
| [60](../lean_direct/DirectArrow_Mordell_Fueter.lean#L60) | `DirectMordellFueter.pow2Tower_eq_iterate` | private | PQ |
| [69](../lean_direct/DirectArrow_Mordell_Fueter.lean#L69) | `DirectMordellFueter.pow2Tower_mono_right` | private | P |
| [75](../lean_direct/DirectArrow_Mordell_Fueter.lean#L75) | `DirectMordellFueter.pow2Tower_mono_left` | private | P |
| [84](../lean_direct/DirectArrow_Mordell_Fueter.lean#L84) | `DirectMordellFueter.tower_shift` | private | P |
| [92](../lean_direct/DirectArrow_Mordell_Fueter.lean#L92) | `DirectMordellFueter.add_left_ge` | private | PQ |
| [94](../lean_direct/DirectArrow_Mordell_Fueter.lean#L94) | `DirectMordellFueter.add_one_pos` | private | PQ |
| [96](../lean_direct/DirectArrow_Mordell_Fueter.lean#L96) | `DirectMordellFueter.left_mul_ge` | private | ∅ |
| [99](../lean_direct/DirectArrow_Mordell_Fueter.lean#L99) | `DirectMordellFueter.right_mul_ge` | private | ∅ |
| [102](../lean_direct/DirectArrow_Mordell_Fueter.lean#L102) | `DirectMordellFueter.mul_pos_one` | private | ∅ |
| [105](../lean_direct/DirectArrow_Mordell_Fueter.lean#L105) | `DirectMordellFueter.square_ge` | private | PQ |
| [110](../lean_direct/DirectArrow_Mordell_Fueter.lean#L110) | `DirectMordellFueter.pow_eight_ge` | private | PQ |
| [115](../lean_direct/DirectArrow_Mordell_Fueter.lean#L115) | `DirectMordellFueter.power_sub_ge` | private | PQ |
| [117](../lean_direct/DirectArrow_Mordell_Fueter.lean#L117) | `DirectMordellFueter.comparison_pos` | private | PQ |
| [122](../lean_direct/DirectArrow_Mordell_Fueter.lean#L122) | `DirectMordellFueter.size_ge` | private | PCQ |
| [127](../lean_direct/DirectArrow_Mordell_Fueter.lean#L127) | `DirectMordellFueter.constantM_ge` | private | PQ |
| [137](../lean_direct/DirectArrow_Mordell_Fueter.lean#L137) | `DirectMordellFueter.constantC_ge` | private | PCQ |
| [147](../lean_direct/DirectArrow_Mordell_Fueter.lean#L147) | `DirectMordellFueter.constantZero_ge` | private | PCQ |
| [159](../lean_direct/DirectArrow_Mordell_Fueter.lean#L159) | `DirectMordellFueter.block_ge` | private | PCQ |
| [171](../lean_direct/DirectArrow_Mordell_Fueter.lean#L171) | `DirectMordellFueter.kappa22_large` | private | PCQ |
| [210](../lean_direct/DirectArrow_Mordell_Fueter.lean#L210) | `DirectMordellFueter.kappa41_large` | private | PCQ |
| [232](../lean_direct/DirectArrow_Mordell_Fueter.lean#L232) | `DirectMordellFueter.kappa37_large` | private | PCQ |
| [249](../lean_direct/DirectArrow_Mordell_Fueter.lean#L249) | `DirectMordellFueter.kappa38_ge_G` | private | PCQ |
| [264](../lean_direct/DirectArrow_Mordell_Fueter.lean#L264) | `DirectMordellFueter.kappa39_large` | private | PCQ |
| [270](../lean_direct/DirectArrow_Mordell_Fueter.lean#L270) | `DirectMordellFueter.kappa40_ge_A` | private | ∅ |
| [277](../lean_direct/DirectArrow_Mordell_Fueter.lean#L277) | `DirectMordellFueter.sumOfTwoBounds_ge_first` | private | ∅ |
| [281](../lean_direct/DirectArrow_Mordell_Fueter.lean#L281) | `DirectMordellFueter.terms_large` | private | PCQ |
| [289](../lean_direct/DirectArrow_Mordell_Fueter.lean#L289) | `fueterPolya_termsConst_ge_tower6_421` | public | PCQ |
| [296](../lean_direct/DirectArrow_Mordell_Fueter.lean#L296) | `fueterPolyaExplicit_implies_ratInjective` | public | PCQ |

### W4L-b3 · 57 theorems

| Line | Theorem | Visibility | Axioms |
|---|---|---|---|
| [20](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L20) | `DirectSubspacePolyAbc.rat_mk_maximal` | private | PCQ |
| [27](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L27) | `DirectSubspacePolyAbc.rat_finite_eval` | private | PCQ |
| [33](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L33) | `DirectSubspacePolyAbc.rat_finite_mul` | private | PCQ |
| [40](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L40) | `DirectSubspacePolyAbc.rat_finite_neg` | private | PCQ |
| [44](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L44) | `DirectSubspacePolyAbc.rat_finite_nonneg` | private | PCQ |
| [49](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L49) | `DirectSubspacePolyAbc.rat_finite_one` | private | PCQ |
| [52](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L52) | `DirectSubspacePolyAbc.rat_finite_zero` | private | PCQ |
| [55](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L55) | `DirectSubspacePolyAbc.rat_integral_cast` | private | PCQ |
| [59](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L59) | `DirectSubspacePolyAbc.rat_finite_int_le_one` | private | PCQ |
| [65](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L65) | `DirectSubspacePolyAbc.rat_finite_nat_le_one` | private | PCQ |
| [69](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L69) | `DirectSubspacePolyAbc.rat_finite_lt_int` | private | PCQ |
| [75](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L75) | `DirectSubspacePolyAbc.rat_inf_abs` | private | PCQ |
| [81](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L81) | `DirectSubspacePolyAbc.rat_inf_nat` | private | PCQ |
| [86](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L86) | `DirectSubspacePolyAbc.rat_inf_mul` | private | PCQ |
| [90](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L90) | `DirectSubspacePolyAbc.rat_inf_neg` | private | PCQ |
| [94](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L94) | `DirectSubspacePolyAbc.rat_inf_mult` | private | PCQ |
| [98](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L98) | `DirectSubspacePolyAbc.rat_infinite_prod` | private | PCQ |
| [107](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L107) | `DirectSubspacePolyAbc.rat_log_discr` | private | PCQ |
| [122](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L122) | `DirectSubspacePolyAbc.rat_integer_finrank` | private | PCQ |
| [136](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L136) | `DirectSubspacePolyAbc.rat_absNorm_span_nat` | private | PCQ |
| [149](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L149) | `DirectSubspacePolyAbc.place_data` | private | PCQ |
| [272](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L272) | `DirectSubspacePolyAbc.spectrum_ext` | private | PCQ |
| [280](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L280) | `DirectSubspacePolyAbc.placePrime_injective` | private | PCQ |
| [306](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L306) | `DirectSubspacePolyAbc.mem_placeSet` | private | PCQ |
| [319](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L319) | `DirectSubspacePolyAbc.mem_support` | private | PCQ |
| [324](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L324) | `DirectSubspacePolyAbc.support_log_le` | private | PCQ |
| [352](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L352) | `DirectSubspacePolyAbc.finite_product_support` | private | PCQ |
| [383](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L383) | `DirectSubspacePolyAbc.no_common_prime` | private | PQ |
| [389](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L389) | `DirectSubspacePolyAbc.finite_max_coprime` | private | PCQ |
| [403](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L403) | `DirectSubspacePolyAbc.finite_b_eq_one_of_c` | private | PCQ |
| [415](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L415) | `DirectSubspacePolyAbc.fin_iSup_eq_of_attain` | private | PCQ |
| [424](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L424) | `DirectSubspacePolyAbc.fin2_iSup` | private | PCQ |
| [435](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L435) | `DirectSubspacePolyAbc.max_mul_nonneg_left` | private | PCQ |
| [445](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L445) | `DirectSubspacePolyAbc.finiteNorm_x` | private | PCQ |
| [452](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L452) | `DirectSubspacePolyAbc.finiteNorm_u` | private | PCQ |
| [460](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L460) | `DirectSubspacePolyAbc.infiniteNorm_x` | private | PCQ |
| [468](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L468) | `DirectSubspacePolyAbc.infiniteNorm_u` | private | PCQ |
| [476](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L476) | `DirectSubspacePolyAbc.finiteNorm_smul` | private | PCQ |
| [484](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L484) | `DirectSubspacePolyAbc.infiniteNorm_smul` | private | PCQ |
| [494](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L494) | `DirectSubspacePolyAbc.height_x` | private | PCQ |
| [500](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L500) | `DirectSubspacePolyAbc.height_smul_u` | private | PCQ |
| [516](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L516) | `DirectSubspacePolyAbc.form_coord` | private | PCQ |
| [522](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L522) | `DirectSubspacePolyAbc.form_infiniteNorm` | private | PCQ |
| [532](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L532) | `DirectSubspacePolyAbc.form_finiteNorm` | private | PCQ |
| [544](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L544) | `DirectSubspacePolyAbc.formHeight_abcL` | private | PCQ |
| [549](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L549) | `DirectSubspacePolyAbc.listHeight_abcL` | private | PCQ |
| [563](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L563) | `DirectSubspacePolyAbc.abcLI01` | private | PCQ |
| [581](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L581) | `DirectSubspacePolyAbc.abcLI02` | private | PCQ |
| [600](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L600) | `DirectSubspacePolyAbc.abc_frames` | private | PCQ |
| [610](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L610) | `DirectSubspacePolyAbc.dotL0` | private | PCQ |
| [613](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L613) | `DirectSubspacePolyAbc.dotL1` | private | PCQ |
| [616](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L616) | `DirectSubspacePolyAbc.dotL2` | private | PCQ |
| [621](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L621) | `DirectSubspacePolyAbc.infinite_local` | private | PCQ |
| [632](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L632) | `DirectSubspacePolyAbc.finite_local` | private | PCQ |
| [649](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L649) | `DirectSubspacePolyAbc.abc_lhs` | private | PCQ |
| [690](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L690) | `DirectSubspacePolyAbc.orthogonal_height` | private | PCQ |
| [717](../lean_direct/DirectArrow_Subspace_PolyAbc.lean#L717) | `effectiveSubspace_implies_polyAbc` | public | PCQ |

### W4L-b4 · 22 theorems

| Line | Theorem | Visibility | Axioms |
|---|---|---|---|
| [10](../lean_direct/Wave34_Verified_Obstructions.lean#L10) | `Wave34.toric_modular_degree_eq` | public | P |
| [36](../lean_direct/Wave34_Verified_Obstructions.lean#L36) | `Wave34.toric_optimal_degree_eq` | public | P |
| [49](../lean_direct/Wave34_Verified_Obstructions.lean#L49) | `Wave34.toric_exists_nontrivial_satisfier` | public | P |
| [55](../lean_direct/Wave34_Verified_Obstructions.lean#L55) | `Wave34.toric_family_exists_nontrivial_satisfier` | public | PQ |
| [63](../lean_direct/Wave34_Verified_Obstructions.lean#L63) | `Wave34.toric_exists_counterexample_without_optimality` | public | P |
| [68](../lean_direct/Wave34_Verified_Obstructions.lean#L68) | `Wave34.toric_exists_counterexample_without_key_hyp` | public | P |
| [104](../lean_direct/Wave34_Verified_Obstructions.lean#L104) | `Wave34.gluingOrder_idempotent_denom` | public | PQ |
| [110](../lean_direct/Wave34_Verified_Obstructions.lean#L110) | `Wave34.gluingOrder_denom_attained` | public | PQ |
| [118](../lean_direct/Wave34_Verified_Obstructions.lean#L118) | `Wave34.gluingOrder_no_nontrivial_idempotent` | public | PCQ |
| [144](../lean_direct/Wave34_Verified_Obstructions.lean#L144) | `Wave34.rankTwo_sturm_purity_bound` | public | PQ |
| [166](../lean_direct/Wave34_Verified_Obstructions.lean#L166) | `Wave34.gluingOrder_exists_nontrivial_satisfier` | public | PQ |
| [173](../lean_direct/Wave34_Verified_Obstructions.lean#L173) | `Wave34.gluingOrder_exists_counterexample_without_bound` | public | PQ |
| [186](../lean_direct/Wave34_Verified_Obstructions.lean#L186) | `Wave34.gluingOrder_exists_counterexample_without_key_hyp` | public | PQ |
| [207](../lean_direct/Wave34_Verified_Obstructions.lean#L207) | `Wave34.tame_radical_disc_conservation` | public | PCQ |
| [311](../lean_direct/Wave34_Verified_Obstructions.lean#L311) | `Wave34.tame_conservation_exists_nontrivial_satisfier` | public | PCQ |
| [328](../lean_direct/Wave34_Verified_Obstructions.lean#L328) | `Wave34.tame_conservation_exists_counterexample_without_nonneg_wild` | public | PCQ |
| [343](../lean_direct/Wave34_Verified_Obstructions.lean#L343) | `Wave34.tame_conservation_exists_counterexample_without_key_hyp` | public | PCQ |
| [355](../lean_direct/Wave34_Verified_Obstructions.lean#L355) | `Wave34.star_histogram_energy_le` | public | PCQ |
| [384](../lean_direct/Wave34_Verified_Obstructions.lean#L384) | `Wave34.star_histogram_attains_equality` | public | PCQ |
| [416](../lean_direct/Wave34_Verified_Obstructions.lean#L416) | `Wave34.star_histogram_exists_nontrivial_satisfier` | public | PCQ |
| [424](../lean_direct/Wave34_Verified_Obstructions.lean#L424) | `Wave34.star_histogram_counterexample_without_pos` | public | PCQ |
| [429](../lean_direct/Wave34_Verified_Obstructions.lean#L429) | `Wave34.star_histogram_exists_counterexample_without_key_hyp` | public | PCQ |

### Other archive members checked for byte identity

The remaining 27 files matched the tar, pinned Git tree, and working tree. They fall outside the five modules’ import closure.

| Archive module | Source SHA-256 |
|---|---|
| AbcInequalityRationals | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` |
| ArtinHolomorphy | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` |
| BogomolovMiyaokaYau | `260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70` |
| BombieriLangConjecture | `9ce019f156c1238c39ead5dfc1f3d694288314fb43ce786f49dcdb7d1b4f16be` |
| BombieriLangHeights | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` |
| BombieriLangHypersurface | `656d1e474e1d75ad4d2750290beeb145f9e67e87819948add4e20e280a4d5e2b` |
| ClassGroupsAndFields | `f9639ab93cd0eabaa42d1cdc0296d9b809e9c266a888864785048431947370af` |
| DedekindConjecture | `80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4` |
| EffectiveMordellSharp | `4f9466274fd650396006e1d18a877d755c09e73ea7d721bc511311e0a1590566` |
| EffectiveRidout | `ce500f6345c95ab8eecc511ab8f7e1187b9ef841be0f943d21fb9b71f4e27a2d` |
| EffectiveRoth | `c7f5da17aac794d893f722db38bf2534de79d57581eecdd2e53d6f3cf576f548` |
| EffectiveShafarevich | `6db94726324e3b09d3a19411c5a3735c53e7ee6b5bfbd566e4d5012b16be32dd` |
| ExtendedRiemannHypothesis | `babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f` |
| FourTermEquation | `d3f2dd28ba65e089b505f5f7b7d706464e4b41dcfa8828cb2b170cd33820ca2e` |
| HeightConjecture | `0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1` |
| LangSilvermanConjecture | `2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1` |
| PolynomialValues | `d354dfbd3fbecd32f074da5291bb9b642f463c50a55f3ad24ce0c7504d61107a` |
| SerreUniformityQuestion | `3b3654d52d7d8096451c355c56aec2aa982cf050ce5f8dd8384aad0d6473f8cc` |
| ShafarevichVarieties | `a753bc1bb1db405210164e92c3853bb2bdc9b36cba8c22ea7befaa2a34f4ca43` |
| SharpMordellConjecture | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| SkolemPositivity | `f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7` |
| SkolemProblem | `5f819c7d08826e7ef3391ecaaf0547d56b1f05c4b093e170213f497bba86a19b` |
| TorsionConjecture | `0fe297372b47e1874fa39ea69fc89ba00b86e05dd263e9aecac934272276f353` |
| UniformBombieriLang | `67d4daeeba9253703487c9841615dcdecb04a47f4baf911fb9728593e371ede4` |
| VojtaConjecture | `85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd` |
| ZilberPinkConjecture | `5f195ecbe9696f46b7e5f3d3a29296116d61c6ecaa4e0591ff724a464e274749` |
| ZilberPinkHeights | `0afd981ec05554a46e72ee968bbe6fb37c12c1820c3668d79bf3634ffbb1bf66` |

## Delivery validation

The submission tool accepted exactly one entry under the requested agent and topic, with evidence level `lean-direct`. The stored bytes matched the validated submission. The requested `validate_wiki.py --math` invocation exited 0. It passed nine attack checks, the arithmetic framework and the B13 SymPy certificate. It reported 17 pages, 41 Lean inventory rows, zero broken internal links, 40 valid ledger/archive pairs and ten pending entries at validation time.

The finished report and the submitted entry passed the requested privacy scan with zero matches. The report's 260 distinct link destinations resolve across 34 pinned sources. A final source check matched all 41 archive and all five candidate SHA-256 digests to the requested commit.
