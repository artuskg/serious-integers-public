# Wave 15R · GPT-6 Pro preflight

Three P0 first messages are ready at research pin `9854b62144bcb2d032233ff0bdd333c316e7e2d9`. Attach the same original TAR to each message. P1, P2 and P3 correspond respectively to the first, second and third accounts in the commissioning brief. P1 and P2 request paper proofs with exact arithmetic. P3 requests one live-compiled Lean source. The brief supplies the historical 14/14 live verbatim compile tally. The measurements below cover the new local preflight. *Original attachment* *(private archive)* · *Strategic reset* *(private archive)*

## Dispatch files

| Prompt and lane | UTF-8 bytes | Lines | SHA-256 of complete message |
|---|---:|---:|---|
| [W15R-6P1 · D · positivity and wild 7/8](web_ui_prompts/prompt_w15r_6p1_6pro_lane_d_positivity_and_wild78.md) | 10,833 | 79 | `7f680f45ef846db4799a4f1f6e8e720f39bdcc4dc9411a6380f68fba2247eada` |
| [W15R-6P2 · C · class conservation and global Stepanov](web_ui_prompts/prompt_w15r_6p2_6pro_lane_c_class_conservation_and_global_stepanov.md) | 11,222 | 87 | `d96191f35cf196ef3b40374c3ce43f6d8d59b2b205efd34d7e5757f0a3e35c07` |
| [W15R-6P3 · A · adelic valuation and elliptic benchmark](web_ui_prompts/prompt_w15r_6p3_6pro_lane_a_unified_adelic_pseudonorm_lean.md) | 22,179 | 260 | `d1cea47ae092ffe06cb55ca4b57377b00bdb39f914931c25354770d57a1e789f` |

## Source and mathematical scope

The original TAR is 346,624 bytes with SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All 41 regular Lean members match the pinned Git blobs and the working source bytes. Together they contain 314,896 bytes and 7,424 LF characters. All 37 archive line-range citations resolve in those exact bytes (20, 3, 14 by prompt). The five P3 source excerpts were also compared byte for byte, including the final LF. All three messages contain explicit rival predictions, a decision tied to a mathematical outcome and the Pure-Mathematical Filter Rule.

- **Lane D.** The prompt fixes the sign of the lower radius bound, the extension-degree normalization, and the reduced bad locus of the marked pair. It asks for the function-field theorem before arithmetic transfer. Gate B #26 establishes the dyadic $7/8$ endpoint by a paper proof with exact computation. The base $5/4$ endpoint on the twist and the separate triadic $1/4$ result have their own evidence. The symbolic constant audit includes the $T_6$ sandwich for `constantZero` and the separate $T_6(421)$ threshold. [Contrarian question](../wave-11/fable_w11_full_hindsight_rereview.md#L233) · [Dyadic extremum and stable comparison](../wave-12/astra_gateb26_audit_fable_m82_smoothcurve.md#L100) · [Triadic valuation proof](../wave-12/fable_audit_w12_p01_p08_swarm.md#L34) · [Sixfold tower audit](../wave-10/fable_audit_w10_05_06.md#L33)
- **Lane C.** One class theorem must recover three independently measured indices. The finite-field control uses the Fermat cubic over every extension of the field of seven elements. The number-field test prices actual power orbits and the signed image after the cheap annihilator is removed. The target sums rational primes. The orientation swap changes the signed observable and preserves its absolute value. [Test C](../wave-10/astra_w10_testc_rankloss.md#L34) · [Factorial covolume](../wave-11/fable_w11_full_hindsight_rereview.md#L39) · [Uniform-lift jet theorem](../wave-12/astra_w12_three_pillar_common_object.md#L46) · [Signed quintic and higher powers](../wave-12/astra_w12_three_pillar_common_object.md#L102)
- **Lane A.** The fixed interfaces are the original archive definitions. The seed gives the integral and logarithmic receivers an exact common local description, checks divisorial negation and zero smooth multipliers, and proves monotonicity of the full two-branch disc bound. Its axis example shows that closure under addition needs proof. The live problem asks for all four derived receivers, positive net primitive count, and both disc–Weil comparisons on the marked elliptic orbit. [Concrete-type rules](../../tools/spec_integrity_checklist.md#L22) · [Comparison and stability quantifiers](../../statements_only/statements_only/SharpMordellConjecture.lean#L638)

## Python starters

Each body contains one Python fence. Its exact UTF-8 payload, including the final LF, ran in a fresh CPython 3.12.16 process with SymPy 1.14.0 and mpmath 1.3.0, under a ten-second subprocess timeout. Wall times include interpreter startup and imports. Both had empty stderr.

| Prompt | Starter bytes | Starter SHA-256 | Wall seconds | Exit |
|---|---:|---|---:|---:|
| P1 | 1,168 | `e48d60c5981b81dbcdd388c6e5cf354e37db673fcb573cf0e5815cee088e6ff8` | 1.104 | 0 |
| P2 | 1,756 | `ce1155105abe3849266ef91ec9120692d431fb97159472a48c36f36bd7f54503` | 0.961 | 0 |

P1 checks the integral exceptional-chart polynomial, its reduction modulo 2, the triadic cubic and derivative, threshold rounding, reduced collisions on nine moving four-pointed lines, and four inner factorial budgets. P2 checks the rank-loss and factorial indices 12 and 288, Hermite determinant 512 and colength 18, annihilation at three labels, the signed power orbits at 5, 7 and 11, and the nine projective points and Jacobi norm 7 on the calibration cubic. The all-extension Weil proof, universal conservation claim and number-field power saving are tasks for the respondent.

## Lean verification

Lean reported 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`. Mathlib's Git HEAD and dependency manifest agree at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Its toolchain file selects v4.34.1. The three TAR-matched imports were freshly compiled into an isolated library. The dependency path exposed the compiler's standard library and the eight official cached packages. The candidate and fresh consumer used a positive 800,000 heartbeat limit.

| Imported archive source | Bytes | SHA-256 of source | Fresh compile seconds |
|---|---:|---|---:|
| `SharpMordellConjecture.lean` | 38,340 | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` | 7.07 |
| `BombieriLangHeights.lean` | 19,290 | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` | 5.25 |
| `HeightConjecture.lean` | 14,124 | `0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1` | 4.97 |

| Product | Bytes | SHA-256 |
|---|---:|---|
| P3 fenced seed, including final LF | 6,321 | `a1abe8cef3e0d4c263073d59bd5ee1d2e7a9f33a45781bc1b74e067b9f13bccd` |
| Replayed seed object | 1,161,528 | `e6d94eac73d28f4be5d5c570f1fffed100b7dec00e2f342abaa14882ab7522de` |
| Fresh consumer reproduced below | 3,098 | `2361991aa8c2d571ca8f2cf99fc22b7276d3dc06d228aaaa87cd98c50e82a7bf` |
| Bounded stored-declaration audit driver | 3,427 | `440b170b1fb7877b63e0a3d934f646fd2ad4a86716805bc51a9539b241b0586c` |
| Pinned verification toolkit | 44,486 | `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9` |
| Cached Mathlib root object | 787,408 | `14aeb8d4c69f45d6d9a29adf04bb5fa23de9a50e1ca7afe3e26316abc69146fe` |

| Operation on the final seed | Wall seconds | Exit and evidence |
|---|---:|---|
| Compile `W15RAdelicSeed.lean` | 4.399 | 0, zero warnings and zero errors |
| Kernel replay, `leanchecker -v W15RAdelicSeed` | 4.056 | 0, named object replayed |
| Toolkit stored-declaration axiom audit and transitive term walk | 6.608 | 0, 30/30 stored declarations, including 23 theorem constants |
| Fresh audit with an 8,000,000 heartbeat limit | 7.000 | 0, same declaration census and positive controls |
| Fresh importing client with exact type ascriptions | 4.352 | 0, 13 examples, zero warnings and zero errors |

The candidate's transitive axiom union was `propext`, `Classical.choice`, `Quot.sound`. Both audits found zero nonstandard axioms, zero `sorryAx` dependencies and zero references to the three archived lowercase `.statement` proofs. All three imported placeholders registered `sorryAx` as positive controls. The separate bounded driver uses the toolkit audit body with a finite heartbeat setting. The extracted P3 Lean fence is byte-identical to the compiled source.

The client checks both exact receiver equivalences, a pure logarithmic power, the two weaker receiver lemmas, monotonicity of `Pair.DiscLe`, and the accepted coordinate axes with their rejected sum. On $y^2=x^3-2x$ it checks $2P=(9/4,-21/8)$, all three values of $x^2/2$, and the three normalized projective heights $\log(2)/4,\log(81)/4,\log(57122)/4$. It rejects the wrong value $f(2P)=1/2$. Its last two ascriptions specialize the original Weil comparisons at $(g,n)=(1,1)$ **conditional on the respective archive proposition**. Constructing the presented family and a uniform disc comparison along the orbit remains the live mathematical task.

<details>
<summary>Exact source of the fresh consumer</summary>

```lean
import W15RAdelicSeed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open W15R SharpMordellConjecture.Arithmetic KaehlerDifferential
open scoped LaurentSeries TensorProduct
noncomputable section

example {F : Type} [Field F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (z : F⸨X⸩)
    (v : AbsoluteValue F ℝ) :
    MilnorWood.IsIntegralForm m A z v ↔
      ∀ W : ValuationSubring F⸨X⸩, (∀ a, algebraMap F F⸨X⸩ a ∈ W ↔ v a ≤ 1) →
        z ∈ unitMultiples W ((fun u : F⸨X⸩ => (LaurentSeries.derivative F u / u)^m) ''
          (Subfield.closure (A : Set F⸨X⸩) : Set F⸨X⸩)) := integral_iff m A z v

example {k K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)
    (z : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) :
    SmoothCurve.IsLogarithmic z v ↔
      ∀ W : ValuationSubring K, (∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) →
        z ∈ unitMultiples W (Set.range fun u : K => SmoothCurve.power k m (u⁻¹ • D k K u)) :=
  logarithmic_iff m z v

example {k K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) (u : K) (v : AbsoluteValue k ℝ) :
    SmoothCurve.IsLogarithmic (SmoothCurve.power k m (u⁻¹ • D k K u)) v := dlog_power m u v

example {p : BombieriLangHeights.AbcStatement.Pair} {m k : ℕ} {f : p.K} :
    BombieriLangHeights.Arithmetic.DivisorialModels.IsDivisorialForm p m k f →
    BombieriLangHeights.Arithmetic.DivisorialModels.IsDivisorialForm p m k (-f) := divisorial_neg

example {L K : Type} [Field L] [Field K] [Algebra L K] (g : ℕ)
    (R : Type) [CommRing R] [Algebra R L] (ω : ⋀[K]^g Ω[K⁄L]) :
    (0 : L) ∈ HeightConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers L R ω :=
  zero_multiplier g R ω

example {F : Type} [Field F] [NumberField F] (p : SmoothCurve.Pair F) {a b : ℝ} :
    p.DiscLe a → a ≤ b → p.DiscLe b := discLe_mono p

example (W : ValuationSubring ℚ) :
    ((1,0) : ℚ × ℚ) ∈ unitMultiples W {((1,0) : ℚ × ℚ), (0,1)} ∧
    ((0,1) : ℚ × ℚ) ∈ unitMultiples W {((1,0) : ℚ × ℚ), (0,1)} ∧
    ((1,1) : ℚ × ℚ) ∉ unitMultiples W {((1,0) : ℚ × ℚ), (0,1)} :=
  ⟨generator_mem W (by simp), generator_mem W (by simp), axes_miss_sum W⟩

example : (2 : ℕ) • P = Q := two_P

example : fValue P = some (1/2) ∧ fValue (2 • P) = some (81/32) ∧
    fValue (3 • P) = some (1/57122) := orbit_values

example : fValue (2 • P) ≠ some (1/2) := by
  rw [orbit_values.2.1]
  norm_num

example :
    (fValue P).map (fun z => Height.logHeight ![(1 : ℚ), z] / 4) = some (Real.log 2 / 4) ∧
    (fValue (2 • P)).map (fun z => Height.logHeight ![(1 : ℚ), z] / 4) = some (Real.log 81 / 4) ∧
    (fValue (3 • P)).map (fun z => Height.logHeight ![(1 : ℚ), z] / 4) = some (Real.log 57122 / 4) :=
  orbit_heights

open SmoothCurve in
example (h : WeilOfDiscs) : ForHeights 1 1 (fun p w c => ∀ b, p.DiscLe b → w ≤ b + c) :=
  h 1 1 (by decide)

open SmoothCurve in
example (h : DiscsOfWeil) : ForHeights 1 1 (fun p w c => p.DiscLe (w + c)) :=
  h 1 1 (by decide)
```

</details>

For replay, extract the P3 Lean fence into `W15RAdelicSeed.lean`. With the pinned binaries and official dependency cache configured, initialize the three archive modules with `tools/lean_4341_toolkit.py init-statements` and its `--modules` option. Use its `compile` command on the extracted file with an explicit output directory and `--timeout 150`. Run a fresh Lean process on the consumer with that output library and the same archive and package search paths. *Compiler, replay and audit implementation* *(private archive)*

## Privacy

**0 hits across all four final Markdown files.** The complete prompt bodies and this receipt were scanned as UTF-8, including all code fences. Seven pattern groups cover machine-local paths, private names and account labels, email addresses, network URLs, session identifiers and stores, private network addresses, and credential formats. A synthetic positive control matched each group. The original attachment is identified separately by its digest. Whole-file SHA-256 for this receipt is supplied in the handoff.

| P1 | P2 | P3 | This receipt |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
