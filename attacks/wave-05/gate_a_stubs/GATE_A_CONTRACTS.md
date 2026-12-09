# Gate-A Pre-Dispatch Cross-Family Specification Contracts (`W5-05`, `W5-07`, `W5-08`)

- **Gate-A Design Author:** Carbon (`Gemini 4 Carbon`)
- **Protocol:** 4-Layer Specification Integrity Protocol ([spec_integrity_checklist.md](../../../tools/spec_integrity_checklist.md))
- **Target Prover Family:** `GPT-6-Pro` (Stage-B Wave 5 Breakthrough Slots `W5-05`, `W5-07`, `W5-08`)
- **Pinned Verification Toolchain:** `Lean 4.34.1` (`commit 5045d0056413266e57c625dcd7c365b10e377c52`) + `Mathlib v4.34.1` (`commit d13f23b723b8a846827a245b89c10fc7d3f11612`) via *lean_4341_toolkit.py* *(private archive)*
- **Precompiled Unmodified Archive Cache:** `<local-path>`

---

## 1. Frozen Gate-A Interface Manifest & SHA-256 Registry

Every stub below imports unmodified `statements_only` modules directly, contains **zero `sorry`**, **zero `admit`**, **zero custom `axiom`**, and **zero `*.statement` references**, and compiled cleanly with **`exit 0`, `0` errors, `0` warnings, `nonstandard=0`**:

| Wave 5 Slot | Frozen Gate-A Stub File | Lines / Bytes | Full SHA-256 Digest | Direct Unmodified `statements_only` Imports | Lean 4.34.1 Exit / Errors / Warnings | Public Theorems Audited (`#print axioms`) | Tag |
|---|---|---:|---|---|---|---|---|
| **`W5-05`** | [GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean](GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean) | `624` / `29,562` | `c539ea3ff22eb91807b7ba82c3834535972998c8f99f978d184a2c8a80ad768f` | `AbcInequalityRelative`, `EffectiveMordellSharp`, `EffectiveRoth` | `0` / `0` / `0` (`4.80s`) | `6 / 6` (`nonstandard = 0`) | `[lean-direct]` |
| **`W5-07`** | [GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean](GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean) | `491` / `25,149` | `dd7560d30068de58f91015026c3ffdcd143dea743398d3687cb662819f237ba3` | `ArtinHolomorphy`, `ExtendedRiemannHypothesis` | `0` / `0` / `0` (`4.53s`) | `5 / 5` (`nonstandard = 0`) | `[lean-direct]` |
| **`W5-08`** | [GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean) | `425` / `21,055` | `d02844afe42ffd29b228e9ce035c422da59ed9373005d694e7db749265d3182e` | `MordellPlaneCurves`, `EffectiveMordell`, `UniformBombieriLang`, `UniformMordellCount`, `BombieriLangHeights` | `0` / `0` / `0` (`4.31s`) | `4 / 4` (`nonstandard = 0`) | `[lean-direct]` |

### Mandatory Dispatch Compliance Clause for `GPT-6-Pro`
1. Place the unmodified `statements_only/*.lean` files and the slot's frozen `GateA_W5_0*.lean` stub in your Lean `4.34.1` project and `import GateA_W5_0*` directly (or include the exact `namespace GateA_W5_0* ... end GateA_W5_0*` block **byte-for-byte unchanged**).
2. **ZERO edits** to any `def` or `structure` inside `GateA_W5_05`, `GateA_W5_07`, or `GateA_W5_08` are permitted. Gate B verifies the stub SHA-256 and checks the exported theorem types via `python3 tools/lean_4341_toolkit.py compile <returned.lean> --expect-theorem ...`.
3. **Zero `sorryAx` and zero custom axioms:** Never reference `*.statement`; take archive `*.Statement` propositions only as explicit hypotheses where specified below.

---

## 2. Exact Pinned Lean `4.34.1` Compile & `#print axioms` Logs

### 2.1 `W5-05` — `GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean`
```text
$ python3 tools/lean_4341_toolkit.py compile attacks/wave-05/gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean
Ensuring precompiled unmodified statements_only .oleans: ['AbcInequalityRelative', 'EffectiveMordellSharp', 'EffectiveRoth']
COMPILED CLEANLY (exit 0, 0 warnings, 4.80s). Auditing axioms...
AXIOM AUDIT: 6 theorems, exit=0, nonstandard=0, tag=[lean-direct] (3.56s)

# axioms.log:
'GateA_W5_05.multiOrbitCubicSystem_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05.auxDiffPoly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05.stub_satisfier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05.stub_falsifier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05.exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05.exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.2 `W5-07` — `GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean`
```text
$ python3 tools/lean_4341_toolkit.py compile attacks/wave-05/gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean
Ensuring precompiled unmodified statements_only .oleans: ['ArtinHolomorphy', 'ExtendedRiemannHypothesis']
COMPILED CLEANLY (exit 0, 0 warnings, 4.53s). Auditing axioms...
AXIOM AUDIT: 5 theorems, exit=0, nonstandard=0, tag=[lean-direct] (3.62s)

# axioms.log:
'GateA_W5_07.rejects_zero_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07.rejects_trivial_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07.stub_satisfier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07.exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07.exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.3 `W5-08` — `GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean`
```text
$ python3 tools/lean_4341_toolkit.py compile attacks/wave-05/gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean
Ensuring precompiled unmodified statements_only .oleans: ['MordellPlaneCurves', 'EffectiveMordell', 'UniformBombieriLang', 'UniformMordellCount', 'BombieriLangHeights']
COMPILED CLEANLY (exit 0, 0 warnings, 4.31s). Auditing axioms...
AXIOM AUDIT: 4 theorems, exit=0, nonstandard=0, tag=[lean-direct] (3.71s)

# axioms.log:
'GateA_W5_08.stub_falsifier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08.stub_satisfier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08.exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08.exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 3. Layer-2 Anti-Vacuity & Falsifiability Verification Matrix

| Slot & Guarded Vulnerability | Locked Anti-Vacuity Definition(s) | Compiled Layer-2 Satisfier Witness | Compiled Layer-2 Falsifier / Rejection Theorem |
|---|---|---|---|
| **`W5-05` Part A:** Zero auxiliary polynomial, single-rational-orbit Halley degree/contact $\ge 3$ collapse (`B85`), fake inflated multiplicity $h$, or uncoupled dummy exponent | `MultiOrbitCubicDatum` ([L101](GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L101)), `MultiOrbitCubicSystem` ([L149](GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L149)), `IsSingleRationalOrbitPullback` ([L85](GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L85)) | `stub_satisfier_check.1` ([L421](GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L421)) + `multiOrbitCubicSystem_sound` ([L169](GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L169), proves coupled `denomScale` + `A_lead` + `R_rem` forces `c * q^(-μ) < \|γ - p/q\|`) | `stub_falsifier_check` ([L534](GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L534)): rejects `P = 0`, rejects `h = 0`, and refutes fake `h = 2` on `X₀ - X₁` via small-`ε` Taylor probe `u = ![min 1 (1/(2 C_arch)), 0]` |
| **`W5-05` Part B:** Trivial/constant cover (`m ≤ 1`), degenerate zero radical (`R_F(x) = 0`), or equal-slope `EffectiveMordellSharp` lift ignoring `B88` conservation | `CoverSavingEnvelopeDatum` ([L274](GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L274)), `NumberFieldCoverSavingMechanism` ([L307](GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L307)), `ExactFixedToSlopeOneGap` ([L335](GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L335)) | `stub_satisfier_check.2` ([L495](GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L495)): asymmetric `B_src = 1/7 < A_src = 4` achieves `A_tgt = 3/2 < 4` on `m = 2, radF = 2` while obeying `radK + discK = 2` | `stub_falsifier_check` ([L534](GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean#L534)): rejects `m ≤ 1`, rejects `radF = 0`, and proves impossibility whenever `A_src ≤ B_src ∧ B_tgt ≤ A_tgt` |
| **`W5-07` Bug Fix #1 (`W4-03`):** Zero weight `w = 0`, index-0-only weight `w 0 = 1, w n = 0` (`a 0 = 0`), and `R ≡ 0` (`J / 0 = 0`) totalized-division vacuity | `AdmissiblePrimeWeight` ([L63](GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L63)), `QuotientPoleDetectorSpec` ([L82](GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L82)) | `stub_satisfier_check.1` ([L436](GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L436)): prime weight supported at `p = 2` (`B = 2`, prime `ℓ¹`-mass `= 1`) | `rejects_zero_weight` ([L341](GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L341)): rejects BOTH `fun _ => 0` AND `indexZeroOnlyWeight` (`w 0 = 1, w n = 0`) for every `B : ℕ` |
| **`W5-07` Bug Fix #2 (`W4-04`):** Single-factor product tautology (`L = 1 * f`) and unbacked entire factors | `GenuineEulerPacket` ([L111](GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L111)), `PacketDecomp` ([L128](GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L128)), `IsArchiveArtinBackedPacket` ([L157](GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L157)) | `stub_satisfier_check.2` ([L436](GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L436)): unramified `(3,6,12,12,15)` & ramified-`41959` `(1,2,4,4,5)` Euler system satisfying `E_J = E_R * E_{χ₃}` and `E_J^2 = E_P * E_Q * E_R` | `rejects_trivial_factor` ([L356](GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean#L356)): rejects every `deg ≤ 1` factor and every factor with `localPoly p = 1` for all `p ≥ B₀` |
| **`W5-08` Bug Fix #3 (`W4-07`):** Nonsmooth zero-distance partner `y ∉ U` (`U = {true} ⊂ Bool, d ≡ 0`) and empty `U = ∅` vacuity, plus Kummer `307 / 65,228` & K3 ADE lattice non-affineness | `SmoothLocusZeroDistPair` ([L53](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L53)), `SmoothLocusZeroDist` ([L60](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L60)), `IsKummerGoodOrbifoldDeletion` ([L97](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L97)), `NonAffineK3ADELatticeSpec` ([L117](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L117)) | `stub_satisfier_check` ([L289](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L289)): proves `SmoothLocusZeroDist` on `ℂ² \ {0}` via entire holomorphic curves `z ↦ exp(z) • p`, constructs rank-2 Jacobian elliptic K3 `NS(S) = ℤ C ⊕ ℤ F` (`H = C + 2F`), and certifies good deletion `univ.erase 0` | `stub_falsifier_check` ([L231](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean#L231)): proves `y ∉ U → ¬ SmoothLocusZeroDistPair U d x y`, refutes Astra's 2-point countermodel `({true} : Set Bool)`, rejects `U = ∅`, and certifies `{0} ⊂ 𝔽₂⁴` is a bad Kummer orbifold |

---

## 4. Locked Target `theorem` Signatures for Wave 5 `GPT-6-Pro` Runs

### 4.1 Slot `W5-05` (`Front 1 Multi-Scale Cubic & Slope-One Beyond Tame Conservation`)
`GPT-6-Pro` MUST `import GateA_W5_05_Front1_Cubic_SlopeOne_Spec` (without editing a single character of `GateA_W5_05`) and export:

#### Mandatory Core Theorems (MUST ALL be proved with `0` `sorryAx` and `0` custom axioms):
```lean
import GateA_W5_05_Front1_Cubic_SlopeOne_Spec

/-- 1. Single-orbit degree/contact floor `3h ≤ ∑ rᵢ dᵢ` AND direct specialization of unmodified
`EffectiveRoth.Statement` to `β^3 - β - 1 = 0` (`plasticCubicPoly`) above `rothExplicitThreshold 3 n`. -/
theorem w5_05_singleOrbit_and_archive_roth :
    GateA_W5_05.Target_W5_05_SingleOrbitAndArchiveRoth

/-- 2. Exact fixed-slope vs `SlopeOneExplicit`/`SlopeTwoExplicit` real envelope gap, full number-field
Tame Radical–Discriminant Conservation Floor (`B88`: `R_F(x) + d_F ≤ R_K(x) + d_K`), and equal-slope
cover obstruction (`A_src ≤ B_src → ¬ (B_tgt ≤ A_tgt)`). -/
theorem w5_05_cover_conservation_and_slope_gap :
    GateA_W5_05.Target_W5_05_CoverConservationAndSlopeGap
```

#### Breakthrough / Sharp-Obstruction Target Signature (prove constructive breakthrough if mathematically achieved; otherwise formalize the sharp multi-orbit rank/scale obstruction directly over `GateA_W5_05.MultiOrbitCubicDatum` / `GateA_W5_05.NumberFieldCoverSavingMechanism`):
```lean
/-- Constructive cubic breakthrough target (`β^3 - β - 1 = 0` below `3 - 1/(2^26 * 3^54)`): -/
theorem w5_05_plastic_cubic_breakthrough :
    GateA_W5_05.Target_W5_05_PlasticCubicBreakthrough

/-- Constructive pure-cubic breakthrough target (`√[3]{2}` below Voutier's `2.4321`): -/
theorem w5_05_pure_cubic_breakthrough :
    GateA_W5_05.Target_W5_05_PureCubicBreakthrough
```

#### Gate-B Verification Command (`W5-05`):
```bash
python3 tools/lean_4341_toolkit.py compile <returned_w5_05.lean> \
  --expect-theorem "w5_05_singleOrbit_and_archive_roth : GateA_W5_05.Target_W5_05_SingleOrbitAndArchiveRoth" \
  --expect-theorem "w5_05_cover_conservation_and_slope_gap : GateA_W5_05.Target_W5_05_CoverConservationAndSlopeGap"
```

---

### 4.2 Slot `W5-07` (`Front 3 Beyond (H1)-(H5) & Absolute Twist Holomorphy on Even A₅ Quintic`)
`GPT-6-Pro` MUST `import GateA_W5_07_Front3_Artin_Reciprocity_Spec` (without editing a single character of `GateA_W5_07`) and export:

#### Mandatory Core Theorems (MUST ALL be proved with `0` `sorryAx` and `0` custom axioms):
```lean
import GateA_W5_07_Front3_Artin_Reciprocity_Spec

/-- 1. Unconditional GRH-free `F₁₂` principal-ideal reciprocity deduction: from ONLY
`charpoly(qα) ∈ ℤ[X]`, `charpoly(pα⁻¹) ∈ ℤ[X]`, `p ≠ q` prime, and `|N_{F₁₂/ℚ}(α)| = p / q`,
constructs degree-1 prime ideals `𝔭_p | p` and `𝔭_q | q` with `[𝔭_p] = [𝔭_q]` in `Cl(F₁₂)`,
forcing equal modulus-1 character values `ψ [𝔭_p] = ψ [𝔭_q]` and refuting any `Q`-spectrum-changing flip. -/
theorem w5_07_grhFree_f12_reciprocity :
    GateA_W5_07.Target_W5_07_GRHFreeF12Reciprocity

/-- 2. Exact two-way `(H5_rel)` ↔ `(H5_abs)` unit transfer between genuine and twin systems,
unboundedness of `InShiftedCoprimeFamily` past every finite conductor cutoff `Q_max`, and
`offCenterFEFactor` symmetry vs `σ → +∞` Euler-normalization failure (`B82`/`B83`). -/
theorem w5_07_converse_and_twin_boundary :
    GateA_W5_07.Target_W5_07_ConverseAndTwinBoundary

/-- 3. Direct archive bridge from unmodified `ExtendedRiemannHypothesis.Statement` (off-line critical-strip
zero-freeness + `A₅` multiplicity-`4k` threshold) and unmodified `ArtinHolomorphy.Statement` (entire
continuation of every `IsArchiveArtinBackedPacket`). -/
theorem w5_07_archive_erh_and_artin_bridge :
    GateA_W5_07.Target_W5_07_ArchiveERHAndArtinBridge
```
*(Plus any new constructive `(H5_abs)` or prime-weighted `QuotientPoleDetectorSpec` theorem stated directly over `GateA_W5_07.AdmissiblePrimeWeight`, `GateA_W5_07.QuotientPoleDetectorSpec`, and `GateA_W5_07.PacketDecomp`.)*

#### Gate-B Verification Command (`W5-07`):
```bash
python3 tools/lean_4341_toolkit.py compile <returned_w5_07.lean> \
  --expect-theorem "w5_07_grhFree_f12_reciprocity : GateA_W5_07.Target_W5_07_GRHFreeF12Reciprocity" \
  --expect-theorem "w5_07_converse_and_twin_boundary : GateA_W5_07.Target_W5_07_ConverseAndTwinBoundary" \
  --expect-theorem "w5_07_archive_erh_and_artin_bridge : GateA_W5_07.Target_W5_07_ArchiveERHAndArtinBridge"
```

---

### 4.3 Slot `W5-08` (`Non-Affine K3/Enriques ADE Complements + Direct R8 / R9 Archive Arrows`)
`GPT-6-Pro` MUST `import GateA_W5_08_Geom_K3ADE_And_R8R9_Spec` (without editing a single character of `GateA_W5_08`) and export:

#### Mandatory `[lean-direct]` Archive Arrows & Leak-Free Geometric Theorems (`0` `sorryAx`, `0` custom axioms):
```lean
import GateA_W5_08_Geom_K3ADE_And_R8R9_Spec

/-- 1. Unconditional `PlaneGenus` equivalence over `AlgebraicClosure ℚ` (`EffectiveMordell.lean` L101). -/
theorem w5_08_unconditional_planeGenus :
    EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus

/-- 2. Full-file `[lean-direct]` archive arrow `R8` (`B76`):
`MordellPlaneCurves.Statement → EffectiveMordell.Statement` (completing the 2-file equivalence SCC). -/
theorem mordellPlaneCurves_implies_effectiveMordell :
    MordellPlaneCurves.Statement → EffectiveMordell.Statement

/-- 3. Full-file `[lean-direct]` cross-cluster archive arrow `R9` (`B77`):
`UniformBombieriLang.Statement → UniformMordellCount.Statement`. -/
theorem uniformBombieriLang_implies_uniformMordellCount :
    UniformBombieriLang.Statement → UniformMordellCount.Statement

/-- 4. Leak-free compact sphere-exit zero-distance theorem producing `SmoothLocusZeroDist U d`
(with BOTH `x ∈ U` AND `y ∈ U`) AND exact `307` good vs `65,228` bad Kummer orbifold classification in `𝔽₂⁴`. -/
theorem w5_08_leakFree_zeroDist_and_kummer_count :
    GateA_W5_08.Target_W5_08_LeakFreeZeroDistAndKummerCount
```

#### Open Geometry Frontier Target Signature (`Non-Affine K3/Enriques ADE` & `E₈(-1)` Log Heights):
```lean
/-- Constructive logarithmic height transfer target (or formal obstruction over
`GateA_W5_08.NonAffineK3ADEGeometricModel` / `GateA_W5_08.DisconnectedE8WeakDelPezzoSpec`): -/
theorem w5_08_logarithmic_special_to_hyperbolic :
    GateA_W5_08.Target_W5_08_LogarithmicSpecialToHyperbolic
```

#### Gate-B Verification Command (`W5-08`):
```bash
python3 tools/lean_4341_toolkit.py compile <returned_w5_08.lean> \
  --expect-theorem "w5_08_unconditional_planeGenus : EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus" \
  --expect-theorem "mordellPlaneCurves_implies_effectiveMordell : MordellPlaneCurves.Statement → EffectiveMordell.Statement" \
  --expect-theorem "uniformBombieriLang_implies_uniformMordellCount : UniformBombieriLang.Statement → UniformMordellCount.Statement" \
  --expect-theorem "w5_08_leakFree_zeroDist_and_kummer_count : GateA_W5_08.Target_W5_08_LeakFreeZeroDistAndKummerCount"
```
