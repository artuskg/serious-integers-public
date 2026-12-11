# Wave 12 · The remaining disc-to-forms pairs

**Pair 4 closes unconditionally.** For every positive genus and all real ε and B, the archive's `PairHeightAt g n r ε B` implies `PoleHeightAt g n r ε (B + 4*r)`. A fresh consumer proved that deleting just this forms conjunct at line 671 preserves the entire `HeightAckermannBounds` predicate. This closes **one of the six** assigned pairs. This module and the earlier Pair 3 proof establish **two of the seven** unconditional disc-to-forms implications. [Pair 4](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3826-L3857) · [Archive conjunction](../../statements_only/statements_only/SharpMordellConjecture.lean#L667-L671) · [Earlier Pair 3](astra_w12_pair3_unconditional_lean.md)

## Disposition of the six archive pairs

| Pair and source line | Disc premise | Result against the literal archive |
| --- | --- | --- |
| 1 · [593](../../statements_only/statements_only/SharpMordellConjecture.lean#L593) | `SharpMordellDisc (nestedBound 24)` and `Least` | **Conditional.** The native route takes a line chart for each split and a sharper normalized intercept for stable splits over base degree greater than one. Either the separate archive `LineHeightWith` clause or its smaller `DiscMordell` clause supplies a route requiring only the chart. [Line route](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5003) · [Smaller-disc route](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5056) · [Native route](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5091-L5131) |
| 2 · [594](../../statements_only/statements_only/SharpMordellConjecture.lean#L594) | `PairHeightDiagonal` | **Conditional** on `HasReductionChart` for each split and exceptional set. The needed model identifies the smooth pointed affine algebra and its gap count, a nonzero radical ideal of the right quotient degree, and the archive's integral `DivisorReduction` at every good place. The reduction includes the section comparison described below. [Model and implication](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4901-L4938) |
| 4 · [671](../../statements_only/statements_only/SharpMordellConjecture.lean#L671) | `PairHeightAt` | **Unconditional**, for the full extension, all positive tensor degrees, and the literal `ack 19 (s+5)+4*s`. The module exports the arrow and the conjunction with the supplied disc clause. [Exact exports](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3826-L3857) |
| 5 · [674](../../statements_only/statements_only/SharpMordellConjecture.lean#L673-L674) | `PairHeightAt` | **Conditional** on `HasDivisorChart` for the rational-support base changes quantified by this row. Separately, `DivisorFormsAt → CanonicalHeightWith` is unconditional at matching parameters. The rational-support hypotheses suffice to construct the marked sections on the prescribed base change. [Base-change theorem](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4761-L4820) · [Disc reduction](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4940) |
| 6 · [677](../../statements_only/statements_only/SharpMordellConjecture.lean#L676-L677) | `LineHeightWith` | **Conditional** on `HasLineChart` for every split genus-zero scheme. The exact diameter bound on the explicit Laurent line holds unconditionally for every distinct tuple of length at least two. [Ring theorem](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3962-L4011) · [Scheme chart](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4834-L4871) · [Row 6](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4951) |
| 7 · [678](../../statements_only/statements_only/SharpMordellConjecture.lean#L678) | `PairHeightAt` | **Conditional** on `HasDivisorChart` for each split. The identification `P.degree = n` follows from `P.Split E n` itself in characteristic zero. The denominator estimate allows the disc witness and the geometric marks to split over different fields. [Split degree](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4695) · [Disc reduction](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4945) |

## Why Pair 4 closes

1. The supplied rational marked sections each have residue degree one. Their centres are distinct, so their divisor has degree n. The ideal defined by the kernels of the supplied evaluations satisfies the literal `Pair.IsIdeal`. Interpolation on distinct characters identifies the quotient rank even when evaluation characters coincide. This also covers the empty tuple. [Residues and degrees](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L2942-L3002) · [Ideal and quotient](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3050-L3170)
2. In the ring where a polar tensor should be regular, consider the ideal of all elements that clear its denominator. If that ideal were proper, a maximal ideal containing it would miss an element of each marked kernel, because a normalized window minus its marked value is a unit. Their product vanishes at every mark and lies outside the maximal ideal, contradicting the archive's clearing-power condition. At an infinite place these differences have holomorphic inverses on the punctured inner disc of radius 1/16. At a finite place the normalized power series has unit constant coefficient and an integral inverse. [Localization](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3179-L3220) · [Both unit proofs](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3246-L3336)
3. Move the disc witnesses and the requested output field to a common finite extension. The full tuple of distinct characters on the finite quotient exhausts the possible embeddings after extension by linear independence of characters. The character-area estimate and finite coefficient estimate then descend with the correct local degrees. For base field F, target E and disc bound h, the output bound is **m[E:F](h + ½ log(256/π)[F:ℚ])**. Since ½ log(256/π) ≤ 4 and [F:ℚ] ≤ r, this gives the archive's additive loss. [Area](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3424) · [Place descent](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3587-L3772) · [Character exhaustion and both ring theorems](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3774-L3823)

## What remains on the scheme side

[lean-direct] The common sufficient premise `SectionChart` is stated at the level of single sections. It requires an actual Laurent expansion whose coordinate algebra generates the embedded function field by fractions. For a section, it requires a power clearing its marked poles into the differential span and a transfer from intrinsic complex mass at most one to the ring character mass at most one. Neither quantitative height inequality is a field of this premise. The contraction of a logarithmic Kähler tensor, vanishing of the negative Laurent coefficients, and the exact leading tangent factor all follow in Lean. The tangent is a single nonzero field element, independent of the place, so its contribution cancels by the product formula. [Logarithmic contraction](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4147) · [Central coefficients](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4230) · [Section comparison and cancellation](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4286-L4356)

[lean-direct] For Pairs 5 and 7, `HasDivisorChart` specifies a downstairs expansion, its vanishing ideal with finite quotient, and upstairs evaluation characters annihilating that ideal, together with the section chart. Geometric points above a closed point are counted by embeddings of its residue field into an algebraic closure. The pullback preserves those points, and each rational marked section upstairs contributes one. This proves the degree half of `SplittingProperties` for **every supplied split**. Constructing a splitting extension for an arbitrary divisor and constructing an affine-complement section chart are separate existence problems. [Divisor chart](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4361-L4386) · [Geometric-point count](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4552-L4714) · [Archive splitting predicate](../../statements_only/statements_only/SharpMordellConjecture.lean#L577-L580)

[lean-direct] For Pairs 1 and 6, translate the marked roots by one of them. At each place, scale by a pairwise difference of maximum absolute value. The resulting monic windows stay bounded at every mark, and the adelic sum is exactly the projective height of all pairwise differences. The ring result uses the positive window index 1 on the explicitly constructed algebra; the index is independent of a scheme genus. The remaining premise constructs a coordinate satisfying `Pair.IsPolynomial`, its distinct factorization over the prescribed field, and the section chart for the associated split. In particular, the ring theorem alone does not construct a coordinate on every genus-zero `SmoothCurve`. [Line algebra and windows](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3869-L3960) · [Diameter](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3962-L4011) · [Precise premise](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4834)

[lean-direct] The three-point sufficiency theorem has a concrete finite-place test. With u the affine coordinate and distinguished point at infinity, du/[u(1−u)] has central coefficient one. It satisfies `IsIntegralForm 1` at every absolute value and the marked polar condition with finite marks 0 and 1. It fails the same polar test with both marks removed. Complex unit mass is a separate hypothesis. [Sufficiency](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4074-L4104) · [Positive and negative controls](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4407-L4500)

## The normalization in Pair 1

[lean-direct] On a stable split the native GLB and disc inequality give `diffHeight α / [E:ℚ] ≤ (1+ε) P.conductor + G s`. The line-height predicate divides by [E:F]. Changing units multiplies the entire right side by [F:ℚ], including **the intercept**. Good reduction bounds [F:ℚ] times the conductor by the archive's unnormalized prime sum plus log absolute discriminant. This leaves [F:ℚ]·G(s). For a degree-one base the original intercept suffices. Two-point diameter height is zero over every number field and requires no stability hypothesis. For a stable split of base degree greater than one, `NormalizedLineIntercept` states the stronger estimate sufficient for the native route. The unrestricted native implication remains open. [Conductor](../../statements_only/statements_only/SharpMordellConjecture.lean#L617-L621) · [Disc normalization](../../statements_only/statements_only/SharpMordellConjecture.lean#L640-L644) · [Archive line height](../../statements_only/statements_only/SharpMordellConjecture.lean#L389-L394) · [Two-point height](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4511) · [Native calculation](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5012-L5043) · [Native sufficient lemma](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5091-L5131)

[lean-direct] The separate `DiscMordell (fun s => ack 19 (s+5))` clause supplies an alternative within the same archive. Lean proves s·ack 19 (s+5) ≤ nestedBound 24 s for every positive s. This absorbs the entire base-degree factor when [F:ℚ] ≤ s. The alternative works at two points and gives exactly line 593 once the line charts exist. [Archive disc clause](../../statements_only/statements_only/SharpMordellConjecture.lean#L766-L769) · [Absorption and reduction](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5045-L5080)

## Rational abc bonus

[lean-direct] The module constructs the actual structure morphism from the Proj of the homogeneous polynomial ring in two variables to Spec F and proves it proper for every field F. The degree-zero part is identified with F. Separate probes on this morphism over ℚ failed to synthesize `SmoothOfRelativeDimension 1` and `GeometricallyIntegral` at the pin. This construction still lacks the full archive `SmoothCurve`, its genus computation, the marked polynomial and the integral model controlling the conductor. The Wave 11 consumer proves `NaturalInequalityAt (1/(s+1)) (exp (G s))` for s ≥ 3 under that explicit model hypothesis. The unconditional rational abc implications remain open. [Proper projective line](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5143-L5169) · [Required curve fields](../../statements_only/statements_only/SharpMordellConjecture.lean#L251-L268) · [Three-point conditional consumer](../lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean#L530-L550)

[lean-direct] There is also a quantitative gap. For every n ≤ s with 3 ≤ s, the literal three-level tower at 12n+90 is **strictly smaller** than ack 19 (s+5), already before exponentiation. The fresh consumer imported the actual abc archive, unfolded its tower, and checked the strict inequality against the exponentiated constant. Thus the known model-conditional `DiscMordell` consumer does not give the advertised tower by monotonicity in the constant. This leaves other proofs of the implication open. [Tower comparison](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5182-L5198) · [Exact abc statement](../../statements_only/statements_only/AbcInequalityRationals.lean#L28-L47)

## Verification on the pinned toolchain

The binary reported Lean **4.34.1**, commit `5045d0056413266e57c625dcd7c365b10e377c52`. The Mathlib checkout was at the toolkit's **v4.34.1** pin `d13f23b723b8a846827a245b89c10fc7d3f11612`. All 41 Lean members matched the supplied tar byte for byte. The isolated archive build used identical copies of both source files. The delivered module imports only `Mathlib` and `SharpMordellConjecture`. *Toolkit pin* *(private archive)* · [Module header](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L1-L17)

| Check | Observed result |
| --- | --- |
| Pinned toolkit compile | Exit 0 in 82.562 s. Zero errors and zero warnings. |
| Independent kernel replay | `leanchecker -v DirectArrow_W12_AllDiscToForms_RemainingPairs` exited 0 in 16.789 s. |
| Serialized declarations | `Lean.collectAxioms` checked **659** declarations, including **550** theorems, in 19.671 s. The audit used the module's stored constant table, including private declarations and generated helpers. Only `propext`, `Classical.choice` and `Quot.sound` occurred. |
| Positive finite heartbeat audit | Candidate and consumers used 1,200,000 heartbeats. The candidate set the synthesis limit to 100,000. The toolkit's generated audit normally disables the elaboration limit. A second complete run at **1,600,000** exited 0 in 36.850 s. It visited **91,488** distinct transitive constants from declaration types and bodies and found **zero** names ending in `.statement`. |
| Contamination control | All candidate roots had zero `sorryAx` and zero custom axioms. The independent lookup of `SharpMordellConjecture.statement` reported `[propext, sorryAx, Classical.choice, Quot.sound]`. |
| Fresh consumers | **17** archive, conditional, and concrete type checks passed in 27.634 s. A separate consumer against the actual abc archive passed **3** checks in 27.497 s. Both exited 0 without warnings. The complete input files appear below. |

| SHA-256 object | Digest |
| --- | --- |
| Supplied tar, 346,624 bytes | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| Archive `SharpMordellConjecture.lean`, 38,340 bytes | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| Independently built `SharpMordellConjecture.olean` | `bef694527e0183b9bd8b06af951e677da1bf7b3a138f593720c00ad1a0c111b8` |
| Bonus archive `AbcInequalityRationals.lean`, 926 bytes | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` |
| Pair 3 source used for the analytic and valuation machinery | `dc7343c7107624576ee3c0f2e4d992fa6e808875ba377618fec0ad3dd798fcc0` |
| W12-L1 source used for coefficient extension and numerical lemmas | `563d7cf1638dc089b32b2f9a149d793282b2fc45dbf4568ce39c3811e1edb732` |
| Delivered module, 273,623 bytes | `e786ae4c8ab9f992e8e752672cf779994d7dc3912fe6109436d1df537352b9c1` |
| Replayed candidate object, 17,019,368 bytes | `0226d360d38a6febb79ae5d2a227042c7fc5f6868e39d6f3da6f8ef69a1238ae` |

The earlier paper and its independent review supplied the seven-row numbering. The current proofs use the archive directly. [Wave 11 seven-row table](../wave-11/fable_w11_smoothcurve_disc_to_forms_and_g0_abc.md#L148-L163) · [Independent synthesis](../wave-11/astra_w11_inspect_fable_post2am_and_synthesis.md#L73-L108) · [W12-L1](../lean_direct/DirectArrow_W12_L1_SharpMordell_DiscToForms_Partial.lean#L176-L263) · [Pair 3](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L3048-L3085)

## Reproduction

From the repository root, this single command compiles, replays and audits the delivered module.

```sh
python3 tools/lean_4341_toolkit.py compile \
  attacks/lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean \
  --timeout 480
```

For the finite-cap rerun and fresh consumers, set `run_dir` to an empty scratch directory, add `--out-dir "$run_dir"` to the compile command above, and initialize the bonus archive in the same toolkit work directory.

```sh
python3 tools/lean_4341_toolkit.py init-statements --modules AbcInequalityRationals
```

Save the following two Lean blocks in `run_dir` under the names shown. The first reduced predicate was built by copying the archive definition and removing just its final `∧ PoleHeightAt …` clause. The reverse implication reconstructs that clause from the unconditional arrow.

<details>
<summary>FreshConsumer.lean</summary>

```lean
import DirectArrow_W12_AllDiscToForms_RemainingPairs
import SharpMordellConjecture

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped LaurentSeries
open NumberField Module Polynomial AlgebraicGeometry
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.MilnorWood
open SharpMordellConjecture.Arithmetic.SmoothCurve
open RemainingDiscForms

/-- Copy of the archive definition, deleting only the final forms conjunct. -/
private def omitted : Prop := ∀ s : ℕ,
  (∀ n ≤ s, LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) ∧ ∀ g, 0 < g →
    (g ≤ s → DiscHeightAt g s (1 / (s + 1)) (ack 19 (s + 5)) ∧
      HeightWith g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)) ∧ ∀ n, g + n ≤ s →
    PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5))

example : HeightAckermannBounds ↔ omitted := by
  constructor
  · intro H s
    obtain ⟨line,curves⟩ := H s
    refine ⟨line,fun g hg => ⟨(curves g hg).1,fun n hn => ((curves g hg).2 n hn).1⟩⟩
  · intro H s
    obtain ⟨line,curves⟩ := H s
    exact ⟨line,fun g hg => ⟨(curves g hg).1,fun n hn =>
      heightAckermann_pair4 s g hg n hn ((curves g hg).2 n hn)⟩⟩

example : ∀ s g : ℕ, 0 < g → ∀ n, g + n ≤ s →
  PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5)) →
  PoleHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s) := pair4

example : ∀ s g : ℕ, 0 < g → ∀ n, g + n ≤ s → PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5)) →
  PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5)) ∧ PoleHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s) := heightAckermann_pair4

example : ∀ g n r : ℕ, 0 < g → ∀ ε B : ℝ,
  PairHeightAt g n r ε B → PoleHeightAt g n r ε (B + 4 * r) := pairHeightAt_to_poleHeightAt

example (s g n : ℕ) (hg : 0 < g) (hgn : g + n ≤ s)
    (D : PairHeightAt g n s (1 / (s+1)) (ack 19 (s+5))) (c : RationalBaseChangeCharts g n s) :
    CanonicalHeightWith g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s) :=
  pair5_of_baseChangeCharts s g n hg hgn D c

example (s n : ℕ) (hn : 2 ≤ n) (hs : n ≤ s)
    (L : LineHeightWith n s (1 + 1/(s+1)) (1 + 1/(s+1)) (ack 16 (s+5)))
    (c : ForSplits 0 n s fun z _ => HasLineChart z) :
    DivisorFormsAt 0 n s (1 / (s + 1)) (ack 16 (s + 5) + 4 * s) := pair6_of_lineCharts s n hn hs L c

example (s n : ℕ) (hn : 2 ≤ n) (hs : n ≤ s)
    (L : LineHeightWith n s (1 + 1/(s+1)) (1 + 1/(s+1)) (ack 16 (s+5)))
    (c : ForSplits 0 n s fun z _ => HasLineChart z) :
    DivisorFormsAt 0 n s (1 / (s + 1)) (nestedBound 24 s + 4 * s) := pair1_of_lineCharts s n hn hs L c

example (s n g : ℕ) (hg : 0 < g) (hgn : g + n ≤ s) (D : PairHeightDiagonal)
    (c : ForSplits g n s fun z S => HasReductionChart z g S) :
    DivisorFormsAt g n s (1 / (s + 1)) (nestedBound 23 s + 4 * s) := pair2_of_reductionCharts s n g hg hgn D c

example {F : Type} [Field F] [NumberField F] {n : ℕ} (α : Fin n → F) (hn : 2 ≤ n)
    (inj : Function.Injective α) (o : Fin n) (E : Type) [Field E] [NumberField E] [Algebra F E] :
    ∃ χ : Fin n → extend (lineRing F) E →ₐ[E] E,
    SamePoints (fun i => lineValue (α i - α o)) χ ∧ ∀ m : ℕ, 0 < m →
      PolarFormsLe m χ (m * finrank F E * (diffHeight α + Real.log (256 / Real.pi) / 2 * finrank ℚ F)) :=
  line_diameter_polar_forms α hn inj o E

example (v : FinitePlace ℚ) :
    ∃ t : ℚ⸨X⸩, t ∈ Subfield.closure (lineRing ℚ : Set ℚ⸨X⸩) ∧
    let ξ := (t*(1-t))⁻¹ * LaurentSeries.derivative ℚ t
    ξ ≠ 0 ∧ IsIntegralForm 1 (lineRing ℚ) ξ v.1 := three_point_line_nonzero v.1

example (s n g : ℕ) (hg : 0 < g) (hgn : g + n ≤ s)
    (D : PairHeightAt g n s (1 / (s+1)) (ack 19 (s+5)))
    (c : ForSplits g n s fun {_F _E} _ _ _ _ _ {P} z _ => HasDivisorChart P z.p z.x n) :
    DivisorFormsAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s) := pair7_of_splitCharts s n g hg hgn D c

example {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] (P : Pair F) :
    ∀ n, P.Split E n → n = P.degree := fun _ z => (degree_of_split z).symm

example {g n r : ℕ} (ε B : ℝ) : DivisorFormsAt g n r ε B → CanonicalHeightWith g n r (1+ε) (1+ε) B :=
  canonicalHeightWith_of_divisorFormsAt ε B

example (s n : ℕ) (hn : 2 ≤ n) (hs : n ≤ s) (D : DiscMordell fun d => ack 19 (d+5))
    (c : ForSplits 0 n s fun z _ => HasLineChart z) :
    DivisorFormsAt 0 n s (1 / (s + 1)) (nestedBound 24 s + 4 * s) :=
  pair1_of_discMordell_and_lineCharts s n hn hs D c

example (s n : ℕ) (hn : 2 ≤ n) (hs : n ≤ s) (D : SharpMordellDisc (nestedBound 24))
    (L : SharpMordellConjecture.Least) (h : NormalizedLineIntercept s n)
    (c : ForSplits 0 n s fun z _ => HasLineChart z) :
    DivisorFormsAt 0 n s (1 / (s + 1)) (nestedBound 24 s + 4 * s) := pair1_of_native_disc s n hn hs D L h c

example (w : FinitePlace ℚ) :
    ∃ η : ℚ⸨X⸩, η.coeff 0 = 1 ∧ IsPolarForm 1 (fun i : Fin 2 => lineValue (![(0:ℚ),1] i)) η ∧
    IsIntegralForm 1 (lineRing ℚ) η w.1 ∧ ¬IsPolarForm 1 (Fin.elim0 : Fin 0 → lineRing ℚ →ₐ[ℚ] ℚ) η :=
  line_log_form_control w.1

example : IsProper (RemainingDiscForms.ProjectiveLine.hom ℚ) := RemainingDiscForms.ProjectiveLine.proper ℚ

#print axioms RemainingDiscForms.heightAckermann_pair4
#print axioms RemainingDiscForms.pairHeightAt_to_poleHeightAt
#print axioms RemainingDiscForms.divisor_disc_to_polar_forms
#print axioms RemainingDiscForms.line_diameter_polar_forms
#print axioms RemainingDiscForms.canonical_of_sectionChart
```

</details>

<details>
<summary>FreshBonus.lean</summary>

```lean
import DirectArrow_W12_AllDiscToForms_RemainingPairs
import AbcInequalityRationals

set_option maxHeartbeats 1200000
open AbcInequalityRationals.AbcStatement

example : AbcInequalityRationals.Statement ↔
    ∀ n : ℕ, NaturalInequalityAt (1/(n+1)) (tower 3 (12*n+90) : ℕ) := Iff.rfl

example (n s : ℕ) (hs : 3 ≤ s) (hn : n ≤ s) :
    tower 3 (12*n+90) < ack 19 (s+5) :=
  RemainingDiscForms.abc_tower_lt_disc_intercept hs hn

example (n s : ℕ) (hs : 3 ≤ s) (hn : n ≤ s) :
    (tower 3 (12*n+90) : ℝ) < Real.exp (ack 19 (s+5) : ℕ) := by
  have h : (tower 3 (12*n+90) : ℝ) < (ack 19 (s+5) : ℕ) := by
    exact_mod_cast RemainingDiscForms.abc_tower_lt_disc_intercept hs hn
  have e := Real.add_one_le_exp (ack 19 (s+5) : ℕ)
  linarith
```

</details>

Run this Python block from the repository root with `run_dir` as its argument. It preserves the generated axiom and positive-control checks, tightens the heartbeat limit, and checks every dependency name for the endpoint suffix.

<details>
<summary>Finite audit and consumer runner</summary>

```python
# Run from the checkout root after the toolkit compile shown in the report.
from pathlib import Path
import json, os, subprocess, sys
sys.path.insert(0, "tools")
import lean_4341_toolkit as t

out = Path(sys.argv[1]).resolve()
env = {**os.environ, "LEAN_PATH": t.lean_env_path(t.DEFAULT_WORK_DIR, [out / "lib"])}
audit = (out / "AxiomAudit.lean").read_text()
old = "set_option maxHeartbeats " + str(0) + " in"
assert audit.count(old) == 1
audit = audit.replace(old, "set_option maxHeartbeats 1600000 in")
anchor = "  let mut failedControls"
assert audit.count(anchor) == 1
audit = audit.replace(anchor, '''  let endpoints := seen.toArray.filter fun n => n.toString.endsWith ".statement"
  unless endpoints.isEmpty do throwError "transitive statements: {endpoints}"
  IO.println s!"DEPENDENCY_CLOSURE {seen.size}; ARCHIVE_ENDPOINTS {endpoints.size}"
''' + anchor)
(out / "FiniteAudit.lean").write_text(audit)
for stem in ("FiniteAudit", "FreshConsumer", "FreshBonus"):
    result = subprocess.run([t.DEFAULT_LEAN_BIN, "-j3", out / (stem + ".lean")],
                            env=env, check=True, text=True, capture_output=True)
    print(result.stdout, end="")
    if stem == "FiniteAudit":
        summary, = (json.loads(line.removeprefix("STORED_DECL_AUDIT ")) for line in result.stdout.splitlines()
                    if line.startswith("STORED_DECL_AUDIT "))
        assert summary["stored_decls_audited"] == 659 and summary["theorems_audited"] == 550
        assert summary["positive_controls_checked"] == 1 and not summary["failed_controls"]
        assert not summary["violations"] and not summary["placeholder_deps"]
```

</details>

## Wiki validation

The protocol validator accepted `20261211-082120_astra-w12-disc-forms_remaining-pairs-lean_3a2b.md`. The offline `validate_wiki.py --math --check-timeout 180` run exited 0 with 23 pages, 41 inventory rows and zero broken internal links. Its 13 attack checks, arithmetic framework and B13 SymPy certificate passed. A separate scan of the Lean module, report and inbox entry returned zero private-path or account-identifier hits.
