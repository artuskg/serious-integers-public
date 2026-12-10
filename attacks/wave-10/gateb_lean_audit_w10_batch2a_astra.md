# Stage B Gate B audit 19 · Wave 10 Batch 2A

**Mechanical PASS for W10-09 and W10-10** at `408d4d95c7391ab02052bcd0db65d4b8474fbd0f`. **[lean-direct] W10-09 proves unconditional local Ogg nonemptiness and derives the first two rational sharp Szpiro bounds from rational ABC alone. [lean-direct] W10-10 proves the eight scoped exports below, including the reduction of the third bound to the bad-prime local index estimate.** Together with W10-01, this leaves one sufficient lemma for E09-Joint, `W1010.BadIndexGoal`. It remains open. The campaign graph has **33 generating SCCs**, falling to **32** if that lemma is proved. [Rational bounds](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L2460-L2503) · [Tamagawa assembly](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L1138-L1195) · [Field branch](../lean_direct/DirectArrow_W10_E09_OverField_Complete.lean#L1507-L1513)

## Source custody and the 69-module census

The 346,624-byte original TAR matched SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` before and after verification. Its 41 distinct regular members had exactly the same names and bytes as the 41 extracted Lean sources and the corresponding Git blobs at the pin. The candidate working files, compiler input copies and pinned blobs also matched byte-for-byte. The shared branch advanced independently to `1799bf8` during the audit. That commit touched other files, and the audit continued against the explicit pin. The two archive source hashes used directly by the candidates were `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` for rational ABC and `b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9` for sharp Szpiro. [Rational ABC](../../statements_only/statements_only/AbcInequalityRationals.lean) · [Sharp Szpiro](../../statements_only/statements_only/SzpiroConjectureSharp.lean)

| Module added after Audit 18 | Physical lines | Bytes | Pinned Git blob | Source SHA-256 |
|---|---:|---:|---|---|
| [W10-09](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean) | 2,639 | 121,865 | `2fcb4b30d0a0c40c87caa56e4adc8a789d26a4bb` | `047ed7bcffe602b416ff1955e677a26a98b2fc086e6292ccae2b0355275197d7` |
| [W10-10](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean) | 1,276 | 59,998 | `27e08b66382e68f367f459368f650eae5faf47dc` | `86e0761049125c8eac9d19f4a324d7a38ec9524cee3b9ee132934ad948571f5e` |
| [Astra BMY](../lean_direct/Wave10_BMY_GlobalModel_And_CrossFileAudit.lean) | 1,187 | 59,915 | `06c7f507bf6e34d41c5eac76d166fd4385fd9274` | `e89f02e20065a0b42a30bb8c8d61f497c26104c5f56cb6d4fe533f7fb374714e` |
| [Astra Core Engine](../lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean) | 1,581 | 74,012 | `606629edad9a4f0c93c70d0ef85fae693023c7f6` | `7fbd98b62148dfba6c2750877f81b219e4bc009f954faa88bac9ebde4b655eb1` |

| Evidence at this pin | Modules | Physical lines | Stored declarations |
|---|---:|---:|---:|
| Audit 18, all earlier receipts matched | 65 | 54,206 | 8,157 |
| Astra-authored modules, **pending independent cross-family review** | 2 | 2,768 | 479 |
| This cross-family audit of the two 6 Pro modules | 2 | 3,915 | 417 |
| **Tracked mechanical census** | **69** | **60,889** | **9,053** |

Every one of the 65 earlier paths matched its Audit 18 SHA-256, Git blob at `eecd64b378064504a3602b481343877da99bbb66` and recorded line count. Its path-sorted ledger hashes to `1a40eb9ad04e8d0f29c1a1f961821cdd657ee1331627ae7eca9a738d8185b318`. Appending the four fresh receipts and sorting in the same tab-separated format (path, lines, declarations, source SHA-256, LF) gives `47476bd9066c33e79c08cbc8a5e6858d1b1781ee94a24480446eeaa9d37fe6f8`. All 69 blobs end in LF. The earlier 65 declaration counts come from their matched receipts. Audit-only consumers are outside this census. [Audit 18](gateb_lean_audit_w10_batch1_astra.md#L7-L25) · *65-row ledger* *(private archive)*

## Build, kernel replay and axiom checks

Lean `4.34.1` reported commit `5045d0056413266e57c625dcd7c365b10e377c52`. Mathlib's checkout and dependency manifests agreed on `d13f23b723b8a846827a245b89c10fc7d3f11612`, and its toolchain file specified `v4.34.1`. All 8,908 primary objects in the eight pinned dependency packages matched their successful build receipts. Nine distinct archive imports for the four new modules and the field consumer were compiled from verified sources in fresh scratch. Each new module ran through `python3 tools/lean_4341_toolkit.py compile <file> --timeout 240`. All times below are measured wall seconds. *Compilation and replay* *(private archive)*

| Module | Compile exit / s | `leanchecker -v` exit / s | Axiom scan exit / s | Stored declarations / theorems | Controls detecting `sorryAx` |
|---|---:|---:|---:|---:|---:|
| W10-09 | 0 / 14.425 | 0 / 5.584 | 0 / 5.748 | 319 / 310 | 2/2 |
| W10-10 | 0 / 6.727 | 0 / 5.202 | 0 / 7.009 | 98 / 89 | 1/1 |
| Astra BMY · mechanical receipt only | 0 / 11.781 | 0 / 4.764 | 0 / 7.617 | 148 / 136 | 7/7 |
| Astra Core Engine · mechanical receipt only | 0 / 14.953 | 0 / 5.751 | 0 / 6.285 | 331 / 292 | 2/2 |

| Replayed object | `.olean` SHA-256 |
|---|---|
| W10-09 | `a0119b19485dbc80721d4a9fec7266ceb28bb21c7803ff9cb6451b02d49e8b66` |
| W10-10 | `7c2c9f4d9e8afde9d7d9b51add8f4632c02aec625e7ac346812c06b777525dc4` |
| Astra BMY | `f44cdd6ed85dfd09aecd7eba61304a7921237280010c2884423075f245118c06` |
| Astra Core Engine | `e2527b7adf40c0705d96d4ff24e7700e68853747b8c7c15edd592e8158abf3f2` |

All four builds had zero warnings and errors. Their scans reported zero nonstandard axioms and zero transitive archive-placeholder dependencies. A source scan excluding comments and strings found zero `sorry`, `admit`, custom `axiom`, `maxHeartbeats 0` or unsafe proof overrides in all 69 tracked proof modules. Both candidates set `maxHeartbeats 1600000`. The immutable archive has one original `sorry` per module. Its imported lowercase `.statement` declarations provided the positive controls. [Candidate options](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L1-L4) · *Placeholder control and transitive scan* *(private archive)*

Two independent consumers enumerated the kernel constants owned by each candidate (including private and generated constants), rejected unsafe, partial or axiom declarations and issued a real `#print axioms` for each name. Comparing the name sets and each axiom set with `Lean.collectAxioms` gave **319/319 + 98/98 = 417/417**, with no missing or extra names. **399** of the 417 were stored theorems. The independent controls also detected `sorryAx` for `AbcInequalityRationals.statement` and `SzpiroConjectureSharp.statement` in W10-09, and `SzpiroConjectureSharp.statement` in W10-10, **3/3 occurrences across two distinct placeholders**. *Toolkit axiom collection* *(private archive)*

| Exact per-declaration axiom set | W10-09 | W10-10 |
|---|---:|---:|
| Empty | 24 | 4 |
| `propext` | 22 | 5 |
| `propext, Quot.sound` | 45 | 12 |
| `propext, Quot.sound, Classical.choice` | 228 | 77 |

## W10-09 · Ogg witnesses and the two rational conjuncts

**[lean-direct] `W1009.oggValues_nonempty` passed the following full type ascription.** Here `oggValues` is the original archive definition. The inputs are exactly a prime, its primality instance, an integral local model and its nonzero discriminant. This includes nonminimal local models and residue characteristics 2 and 3. [Locked types](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L162-L175) · [Archive witness set](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L189-L196)

```lean
∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
  W.Δ ≠ 0 → (oggValues (W.baseChange ℚ_[p])).Nonempty
```

The proof constructs an integral model `V` of the given curve and a literal Tate symbol `κ`. In the scaling case the discriminant valuation drops by exactly 12. Star progression is bounded by the discriminant valuation. The witness is `V.Δ.valuation + 1 - κ.componentCount`, and the component-count inequality proves the defining Ogg equation after natural subtraction. Thus the infimum used by the conductor has an actual member. [Scaling](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L700-L721) · [Star termination](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L799-L821) · [Component bound](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L345-L368) · [Existence and witness](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L927-L966)

**[lean-direct] `W1009.abcRationals_implies_overRationals_conj1_and_conj2` has `AbcInequalityRationals.Statement` as its sole conjectural premise.** The fresh consumer unfolded `SzpiroConjectureSharp.OverRationals`, opened its six binders, extracted the first conjunct and the first conjunct of the remaining pair, then restored the same binders. Lean verified that placing rational ABC before that expression gives the candidate's complete type by definitional equality. The consumer also took both projections from the actual archive proposition. [Literal three conjuncts](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L241-L251) · [Candidate endpoint](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L2493-L2503)

For every `n : ℕ` and nonsingular globally minimal `W : WeierstrassCurve ℤ`, the quantified real `B` is fixed by the archive equality with `sizeRoot` at `ε = 1/(n+6)`, `integerConstant (n+5)` and the literal conductor. The conclusion is $\max(\max(|c_4|^3,c_6^2),1728|\Delta|)\le B^{12}$ together with $\mathrm{faltingsHeightInt}(W)\le\log B$. The proof specializes rational ABC at `n+5` and identifies the two archives' tower constants. For nonzero $c_4,c_6$, it bounds the gcd times the radical by the weighted product `36 · |c₄| · |c₆| · N`. This avoids the raw radical divisibility refuted in Audit 18. Separate estimates at 2 and 3 and the Ogg lower bounds supply the additive terms. If either invariant vanishes, the corresponding bound divides `2^21 · 3^16 · N^5`. [Wild and tame caps](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L1472-L1523) · [Weighted divisibility](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L1686-L1700) · [Exceptional bounds](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L1894-L1980) · [ABC specialization](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L2322-L2335) · [Final case split](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L2460-L2491)

The audit kernel-replayed both inequalities on `y² + y = x³` ($c_4=0$, $\Delta=-27$) and `y² = x³ - x` ($c_6=0$, $\Delta=64$), for every `n` with rational ABC as the only assumption. It established global minimality for both from the twelfth-power-free criterion, and unconditional Ogg nonemptiness at their bad primes 3 and 2 respectively. In the height proof the module splits on Bochner integrability. The integrable branch gives the disc lower bound, and the other branch uses the archive's undefined-integral convention. The previously audited nonsingular integrability theorem rules out the latter branch on the claimed domain. [Minimality criterion](../lean_direct/DirectArrow_W10_E09_OverRationals_Partial.lean#L1211-L1244) · [Height proof](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L2028-L2108) · [Nonsingular integrability](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L178-L185)

## W10-10 · eight exact exports and the Type III boundary

Each row is **[lean-direct]** at its stated scope. Lean checked a separately written full type for every export against the declaration's kernel type. The local index throughout is `(AddSubgroup.closure (nonsingularPoints U)).index` on the actual affine point group. [Archive definitions](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L221-L232)

| Export in `W1010` | Verified scope |
|---|---|
| `normalized_index_le_two` | Every prime including 2 and 3. For `U : WeierstrassCurve ℤ_[p]`, require `p` to divide every coefficient and `p² ∤ a₄`. Then `localIndex U ≤ 2`. No minimality or finite-index premise. [Two-label proof](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L873-L903) |
| `index_one_of_unit_typeII` | `IsTateForm (C • U) .typeII` for an integral unit change `C` gives `localIndex U = 1`, in every residue characteristic. [Type-II proof](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L555-L561) |
| `index_one_of_unit_quadratic_no_root` | On `C • U` require `p ∣ a₁,a₂`, `a₃ = p r`, `p² ∣ a₄` and `a₆ = p² s`. If `z² + r̄z = s̄` has no solution in `ZMod p`, then `localIndex U = 1`. [Residual test](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L571-L583) |
| `index_one_mordell50_at_five` | `y² = x³ + 50` has index one at 5. The residual equation `z² = 2` has no root in `ZMod 5`. [Concrete proof](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L383-L395) |
| `pointUnitChangePadic_mem_iff` | The map from points of `C • U` to points of `U` preserves membership in `nonsingularPoints` in both directions. Transport of a nontrivial quotient bound would also need compatibility with addition or a direct subtraction proof. [Map and membership](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L656-L676) |
| `tamagawaProduct_eq_one_of_squarefree_disc` | Every nonsingular integral model with squarefree `Δ.natAbs` has Tamagawa product one. A replayed example is `y² + y = x³ − x` with `Δ = 37`. [Product identity](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L1118-L1136) |
| `tamagawaProduct_bound_of_badPrime_bounds` | For a nonsingular integral `W`, bad-prime bounds on that `W`, `B > 0`, `abs(Δ) ≤ B¹²` and every natural `k ≥ 1` give $T(W)\le(2k)^{2^k}B^{12/k}$. The finite-product step uses the literal natural-valued archive product before casting to the reals. [Local-to-global estimate](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L1039-L1058) · [Archive specialization](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L1138-L1154) |
| `overRationals_of_firstTwo_and_badIndex` | `BadIndexGoal → FirstTwoRationalConjuncts → SzpiroConjectureSharp.OverRationals`. The proof derives `B > 0` and `abs(Δ) ≤ B¹²` from the archived size formula, nonsingularity and conjunct 1. [Assembly](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L1156-L1195) |

**Type III needs a chart qualification.** In the normalized case the Boolean labels are membership and nonmembership in the literal set. The chord and tangent calculation proves that points with the same label have difference in its subgroup closure. A scratch corollary also verified that `IsTateForm U .typeIII` together with `p ∣ a₁,a₂` implies `localIndex U ≤ 2` at every prime. If `p² ∣ a₄` on such a chart, the formula for `b₈` would give `p³ ∣ b₈`, contradicting the literal type-III condition. [Archive Tate forms](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L176-L187) · [Point calculation](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L719-L832) · [Quotient injection and two labels](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L873-L903)

Two replayed counterexamples show why the normalization cannot be read off the literal symbol on the original model, even under global minimality. Coefficients are ordered `(a₁,a₂,a₃,a₄,a₆)`. Both examples are nonsingular, globally minimal and satisfy `IsTateForm .typeIII` at the indicated prime.

| Prime | Integral coefficients | Discriminant | Failed hypothesis |
|---:|---|---:|---|
| 2 | `(0,1,0,2,0)` | −448 | `2 ∤ a₂` |
| 3 | `(2,−1,0,3,0)` | −1728 | `3 ∤ a₁` |

The pairs `(b₂,b₈)` are `(4,−4)` and `(0,−9)`, respectively. The examples refute the inference from the symbol to the coefficient hypotheses. Computing either index requires a separate argument. For the actual normalized models `y² = x³ + px` the consumer obtained the upper bound at both 2 and 3 and exhibited both labels for every prime. The point at infinity lies in the set, and `(0,0)` lies outside it. The latter point is nonsingular over `ℚ_[p]` and singular after reduction. A second pair of scratch witnesses checked the helper `NoSingularIntegralPoint` directly. It holds for `y² = x³ + 5` at 5 and fails for `y² = x³ + px`. The explicit positive/negative pair for this custom helper is audit evidence. The candidate proves the general sufficient criteria. Its separate same-file companion requirement for this helper remains open. [Helper predicate and use](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L513-L561) · [Negative-label criterion](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L834-L849) · [Gate A and Gate B](../../tools/spec_integrity_checklist.md#L9-L43)

## The single remaining implication

A fresh consumer established by `rfl` that `W1009.Conj12Goal` is `AbcInequalityRationals.Statement → W1010.FirstTwoRationalConjuncts`. It then composed the three unchanged modules. The following proof gives the exact archive target with the one outstanding lemma made explicit.

```lean
example (hlocal : W1010.BadIndexGoal)
    (hF : AbcInequalityFields.Statement) (hQ : AbcInequalityRationals.Statement) :
    SzpiroConjectureSharp.Statement :=
  ⟨abcFields_implies_szpiroSharp_overField hF,
   W1010.overRationals_of_firstTwo_and_badIndex hlocal
     (W1009.abcRationals_implies_overRationals_conj1_and_conj2 hQ)⟩
```

`BadIndexGoal` is exactly the statement below. It applies to integer models satisfying the two archive hypotheses and quantifies over *every* prime divisor of their discriminant. W10-10 covers discriminant order one and the explicit classes above. The general multiplicative and deeper additive cases still need control of the cosets of the actual subgroup. One sufficient construction gives at most `vₚ(|Δ|)` labels with equal labels implying `P − Q ∈ AddSubgroup.closure (nonsingularPoints U)`. This is a sufficient remaining lemma for the audited route. No converse from the global inequality was used. [Exact remaining type](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L110-L115) · [Order-one case](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L179-L209) · [Representative and label lemmas](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L13-L34)

```lean
∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
  ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ W.Δ →
    localIndex (W.baseChange ℤ_[p]) ≤ W.Δ.natAbs.factorization p
```

The consumer checked **11 complete type identities** (two W10-09, eight W10-10, one W10-01) and the separate archive projection, then compiled and kernel-replayed with exits 0 in **17.774 s / 5.120 s**. The conditional joint theorem used exactly the three standard axioms. Composing it with the previously replayed R3 proof also gave `SzpiroConjecture.Statement`, with exits 0 in **4.373 s / 5.173 s**. The W10-01 and R3 objects and their source hashes matched their prior receipts. A separate consumer rejected four deliberate type changes and checked all 399 candidate theorem types against the unrestricted bad-index, rational, joint and unnormalized type-III targets. There were zero exact matches. [Field theorem](../lean_direct/DirectArrow_W10_E09_OverField_Complete.lean#L1507-L1513) · [Sharp-to-ordinary theorem](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L240-L242) · [Original E09 target](../wave-07/web_ui_prompts/prompt_w7_l1_6pro_e09_joint_abc_szpiro_sharp.md#L19-L43)

**[computed] 33 generating SCCs now, 32 conditional.** Recomputing closure on the pinned nine unary edges and E08 hyperedge gave 40 unary SCCs on 41 archive files. Omitting sharp Szpiro from the 33 generators reaches 39/41 files plus `OverField` and the first two rational bounds. Sharp and ordinary Szpiro are the two missing files. Supplying `BadIndexGoal` alongside those 32 generators reaches **41/41** via the replayed composition and R3. Removing any one of those 32 again loses coverage. [Pinned graph and counting convention](../checks/webui_audit_w4_08_carbon_check.py#L376-L426)
