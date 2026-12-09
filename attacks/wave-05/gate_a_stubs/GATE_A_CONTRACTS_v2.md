# Gate-A v2 Hardened Cross-Family Specification Contracts (`W5-05`, `W5-07`, `W5-08`)

- **Gate-A Design Author:** Carbon (`Gemini 4 Carbon`) — v2 Hardening Pass
- **Red-Team Audit Addressed:** Astra `6.2 max` Cross-Family Red-Team Audit ([gateb_c3r_and_gatea_review_astra.md](../gateb_c3r_and_gatea_review_astra.md), commit `df16c9d`, 13 scratch modules / 71 adversarial proofs)
- **Protocol:** 4-Layer Specification Integrity Protocol ([spec_integrity_checklist.md](../../../tools/spec_integrity_checklist.md))
- **Target Prover Family:** `GPT-6-Pro` (Stage-B Wave 5 Breakthrough Slots `W5-05`, `W5-07`, `W5-08`)
- **Pinned Verification Toolchain:** `Lean 4.34.1` (`commit 5045d0056413266e57c625dcd7c365b10e377c52`) + `Mathlib v4.34.1` (`commit d13f23b723b8a846827a245b89c10fc7d3f11612`) via *lean_4341_toolkit.py* *(private archive)* and `leanchecker -v`
- **Precompiled Unmodified Archive Cache:** `<local-path>`

---

## 1. Frozen Gate-A v2 Interface Manifest & SHA-256 Registry

All three hardened v2 modules directly import unmodified `statements_only` modules, contain **zero `sorry`**, **zero `admit`**, **zero custom `axiom`**, and **zero `*.statement` references**, compile cleanly with **`exit 0`, `0` errors, `0` warnings, `nonstandard=0`**, pass `leanchecker -v` (`rc = 0`), and pass a full imported-environment `Lean.collectAxioms` scan across all **785 / 785** stored kernel declarations (including all private lemmas):

| Wave 5 Slot | Hardened Gate-A v2 Stub File (`namespace`) | Lines / Bytes | Full SHA-256 Digest | Direct Unmodified `statements_only` Imports | Lean 4.34.1 Exit / Errors / Warnings | `leanchecker -v` | Public Theorems / All Stored Decls (`nonstandard=0`) | Tag |
|---|---|---:|---|---|---|---|---|---|
| **`W5-05` v2** | [GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean) (`GateA_W5_05_v2`) | `1156` / `58,666` | `10cb4e5d7dbe90dc12b966641524acd11ec8cd4a2054a0bf01dbe326a9330f3d` | `AbcInequalityRelative`, `EffectiveMordellSharp`, `EffectiveRoth` | `0` / `0` / `0` (`8.10s`) | `rc = 0` | `11 / 11` public (`239 / 239` stored) | `[lean-direct]` |
| **`W5-07` v2** | [GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean) (`GateA_W5_07_v2`) | `1208` / `58,853` | `ac82913873fc2a19991f98ab24f5ed283538e767bcacd5186a5088fc6181524b` | `ArtinHolomorphy`, `ExtendedRiemannHypothesis` | `0` / `0` / `0` (`27.11s`) | `rc = 0` | `9 / 9` public (`407 / 407` stored) | `[lean-direct]` |
| **`W5-08` v2** | [GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean) (`GateA_W5_08_v2`) | `821` / `41,907` | `74732be8b25c9bac27fd9ab3cbe097b39c931479327c300094e53b4ee083f8b7` | `MordellPlaneCurves`, `EffectiveMordell`, `UniformBombieriLang`, `UniformMordellCount`, `BombieriLangHeights` | `0` / `0` / `0` (`27.25s`) | `rc = 0` | `13 / 13` public (`139 / 139` stored) | `[lean-direct]` |

### Preservation of Frozen v1 Files (Audit Link Integrity)
All four original v1 files remain byte-for-byte untouched so every line reference in Astra's audit report (`df16c9d`) remains permanently valid:
- [GATE_A_CONTRACTS.md](GATE_A_CONTRACTS.md): `3478e63bb301215cfc652334aebdeb00f8a141ed974d386625ac7bfaff48c378`
- [GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean](GateA_W5_05_Front1_Cubic_SlopeOne_Spec.lean): `c539ea3ff22eb91807b7ba82c3834535972998c8f99f978d184a2c8a80ad768f`
- [GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean](GateA_W5_07_Front3_Artin_Reciprocity_Spec.lean): `dd7560d30068de58f91015026c3ffdcd143dea743398d3687cb662819f237ba3`
- [GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec.lean): `d02844afe42ffd29b228e9ce035c422da59ed9373005d694e7db749265d3182e`

---

## 2. Complete Mapping of Astra `6.2 max`'s 13 Scratch Modules to v2 Closures & Regression Theorems

Every single one of the 13 scratch modules in [gateb_c3r_and_gatea_review_astra.md](../gateb_c3r_and_gatea_review_astra.md#L228-L1320) has been accounted for, with compiled kernel regression rejection theorems for every Gate-A exploit:

| # | Astra Scratch Module (`df16c9d`) | Target / Adversarial Exploit Uncovered | Exact Hardened v2 Definition & Line Range | Compiled v2 Kernel Regression Rejection / Soundness Theorem |
|---:|---|---|---|---|
| **1** | `ProbeB.lean` ([L229](../gateb_c3r_and_gatea_review_astra.md#L229)) | Gate-B audit of `Wave14_Front2_Front3_Algebraic_Formal.lean` (`B55` positive-modulus iff, `B60` `a ≠ 0 ∨ 0 < b`, `W4-08` `join_free_fails_iff` & trivial-line control warning). | Applied as anti-vacuity design rule across all v2 falsifiers: every v2 negative control refutes an actual counterfeit model rather than scalar arithmetic in a 1D space. | Verified across all v2 `rejects_astra_*` theorems below (`33/33` public theorems clean). |
| **2** | `ProbeQuotient.lean` ([L338](../gateb_c3r_and_gatea_review_astra.md#L338)) | Gate-B audit of `Wave14` `EffectiveQuotient`: verified quotient representation action on every class, noting that arithmetic `L`-function conclusions require an explicit bridge. | `W5-07 v2` explicitly bridges `PacketDecomp` (`E_J = E_R * E_{χ₃}`) to `ArtinHolomorphy.Statement` (`f_J s = f_R s * f_chi3 s` on `1 < s.re`) at [GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean:456](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L456) and binds `QuotientPoleDetectorSpec` via `LSeriesHasSum` ([L114](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L114)). | `GateA_W5_07_v2.rejects_astra_blind_pole_detector` ([L592](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L592)). |
| **3** | `ProbeSingle.lean` ([L409](../gateb_c3r_and_gatea_review_astra.md#L409)) | **`W5-05` Exploit (`Single.fake_rational_map`, L487):** `IsSingleRationalOrbitPullback` accepted `den := fun _ => 0` (`P = X₀, num = f, den = 0`). Also noted v1's single-datum satisfier used `γ = 0` instead of an actual cubic root. | `IsSingleRationalOrbitPullback` ([GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean:106](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L106)) now requires `1 ≤ m ∧ ∀ i, den i ≠ 0`; `MultiOrbitCubicDatum` ([L145](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L145)) requires `hcubic : IsIrreducibleCubicRoot f γ`. | `GateA_W5_05_v2.rejects_astra_zero_denom_rational_map` ([L661](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L661)) + `stub_satisfier_check.1` at actual cubic root `γ = ∛2` ([L873](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L873)). |
| **4** | `CubicCheat.lean` ([L506](../gateb_c3r_and_gatea_review_astra.md#L506)) | **`W5-05` Exploit (`CubicCheat.datum` / `fromGain` / `system_iff_gain`):** Repackaged any bare `HonestIrrationalityGain` into `MultiOrbitCubicSystem` using `P = X₀ - X₁`, single-orbit shift `t ↦ (t, t + 1)` (`pVec = ![p, p+q], qVec = ![q, q]`), `denomScale = 1`, `R_rem = 0`, `A_lead = \|γ - p/q\|⁻¹`, and dummy `denomExp / archGainExp = 2 / 1`. | `IsDivisibleByLinearDiff` ([L119](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L119)), `primaryUnivariateSpecialization` ([L126](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L126)), `MultiOrbitCubicDatum` ([L145-183](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L145)): forbids `X_i - X_j - c ∣ P`, enforces `∑ (r i : ℝ)/(hVec i : ℝ) < 3`, requires `\|p_i/q_i - γ\| ≤ 1/4` for all `i`, non-constant `X₀`-specialization, integer witness `N_int = denomScale * P(...)`, and deletes `A_lead`/`R_rem`/`denomExp`/`archGainExp`. Breakthrough targets ([L601-619](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L601)) also assert the direct all-`q > 0` inequality `c / q^μ < \|γ - p/q\|`. | `GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one` ([L676](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L676)) + `multiOrbitCubicSystem_sound` ([L346](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L346)). |
| **5** | `ProbeRothReuse.lean` ([L664](../gateb_c3r_and_gatea_review_astra.md#L664)) | **`W5-05` Exploit (`Reuse.both_from_archive`):** Fed `EffectiveRoth.Statement` (`μ = 9/4`) into `CubicCheat.fromGain` to satisfy both cubic breakthrough targets without building any multi-orbit Padé polynomial. | Blocked because `CubicCheat.fromGain` is rejected at every step (`X₀ - X₁` linear difference forbidden, `(p, p+q)/q` rejected by `hcoords_near`, `A_lead = \|γ - p/q\|⁻¹` deleted, and `hinteg_witness` + `hprimary_nonconst` + `harch_contact` force genuine degree-growing Padé families). | `GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one` ([L676](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L676)). |
| **6** | `ProbeGap.lean` ([L710](../gateb_c3r_and_gatea_review_astra.md#L710)) | **`W5-05` Exploits (`ChecksGap.projection`, `negative_slope_fractional_degree`, `cover_target_iff`):** `NumberFieldCoverSavingMechanism` stored `impliesTargetAt` directly as a field with no height link between `x` and `y`; `CoverSavingEnvelopeDatum` accepted `m = 5/2, B_src = -2, B_tgt = -5, radK = 0`; `ZeroCoverSiegelFixedSlopeAbc` was omitted from `Target_W5_05_CoverConservationAndSlopeGap`. | `NumberFieldCoverSavingMechanism` ([L523-543](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L523)) removes `impliesTargetAt`, requires `h(x) ≤ [K:F] * h(y)`, and derives `AllFieldsAt` from source `AllFieldsAt A₀ B₀ C₀ E₀`. `CoverSavingEnvelopeDatum` ([L487-516](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L487)) enforces `m : ℕ` (`2 ≤ m`), `0 < radK`, `0 ≤ B_src`, `0 ≤ B_tgt`. `ZeroCoverSiegelFixedSlopeAbc` locked in `Target_W5_05_CoverConservationAndSlopeGap` ([L625](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L625)); clean transfer in `Target_W5_05_CoverSlopeOneTransfer` ([L634](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L634)). | `GateA_W5_05_v2.coverSavingMechanism_sound` ([L547](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L547)) + `GateA_W5_05_v2.rejects_astra_cover_exploits` ([L729](GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean#L729)). |
| **7** | `Probe07.lean` ([L776](../gateb_c3r_and_gatea_review_astra.md#L776)) | **`W5-07` Exploits (`composite_mass` / `cancel_on_composite`, `blind_at_pole`, `empty_character_cheat`):** (a) `dirty T` (`w 2 = 1, w 4 = T`) passed `AdmissiblePrimeWeight`; (b) `dummyDetector` passed `J/R = (s-1)⁻¹` with `cancelBound = 0, kernelSensitivity = 1`; (c) `CharAt := fun _ => Empty` made all `H5` predicates vacuous. | (a) `AdmissiblePrimeWeight` ([GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean:87](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L87)) requires `∀ n, ¬ Nat.Prime n → w n = 0`; (b) `ConvergentQuotientChannel` ([L114](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L114)) & `QuotientPoleDetectorSpec` ([L142](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L142)) bind `LSeriesHasSum`, holomorphy + residue lower bound on `genuine`, and strict separation vs `poleBearing`; (c) `DegreeThreeTwistSystem` ([L361](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L361)) requires `Nonempty (CharAt q)` + prime multiplicity `≥ 2`. | `rejects_astra_composite_and_zero_weights` ([L487](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L487)), `rejects_astra_blind_pole_detector` ([L592](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L592)), `rejects_astra_empty_and_unit_twist_systems` ([L556](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L556)). |
| **8** | `ProbeConverse.lean` ([L878](../gateb_c3r_and_gatea_review_astra.md#L878)) | **`W5-07` Gap (`ChecksConverse.converse`):** v1 `Target_W5_07_ConverseAndTwinBoundary` omitted `offCenterFEFactor 2 ≠ 0` (mentioned in docstring) and never requested positive separation between finite-cutoff and absolute `H5`. | `Target_W5_07_ConverseAndTwinBoundary` ([L425-436](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L425)) explicitly requires BOTH `∀ Q_max, ∃ sys, SatisfiesFiniteCutoffH5 Q_max sys ∧ ¬ SatisfiesAbsoluteH5 sys` AND `offCenterFEFactor 2 ≠ 0`. | Locked in `Target_W5_07_ConverseAndTwinBoundary` ([L425](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L425)). |
| **9** | `ProbeModels.lean` ([L933](../gateb_c3r_and_gatea_review_astra.md#L933)) | **`W5-07` Exploits (`pole_residue`, `pole_at_one`, `a_unit_shifted_family_has_no_untwisted_constraint`):** `CharAt := fun _ => Unit` with `L_shiftedTwist = 1` left `L_untwisted = f` arbitrary and ignored primitive-character multiplicity growth; `dummyDetector` admitted simple pole `(s-1)⁻¹` at `s = 1`. | `DegreeThreeTwistSystem` ([L361-376](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L361)) requires `∃ χ₁ χ₂ : CharAt p, χ₁ ≠ χ₂` for prime `p ≥ 5` in `ℱ₃`, plus right-half-plane holomorphy (`1 < s.re`) and Euler normalization (`→ 1` at `+∞`) on `L_untwisted` and `L_shiftedTwist`. | `GateA_W5_07_v2.rejects_astra_empty_and_unit_twist_systems` ([L556](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L556)) & `rejects_astra_blind_pole_detector` ([L592](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L592)). |
| **10** | `ProbePacket.lean` ([L990](../gateb_c3r_and_gatea_review_astra.md#L990)) | **`W5-07` Exploits (`repeated_scalar_packet`, `any_spectrum_flip`):** `PacketDecomp` accepted `Q_pkt = R_pkt` and pure scalar powers `(1 - X)^d`; `SpectrumFlipSeparatesPair` accepted `fun n => if n = C.q then 0 else 1`. | `PacketDecomp` ([L241-288](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L241)) binds exact `A₅` Frobenius polynomials over `ℤ[φ]` (`1A, 2A, 3A, 5A, 5B`), anchors `2 ↦ 5B, 3 ↦ 3A, 47 ↦ 5B`, and enforces `Q_pkt.localPoly p ≠ R_pkt.localPoly p` at infinitely many primes. `SpectrumFlipSeparatesPair` ([L336-347](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L336)) enforces `coeff 0 = 1` and `natDegree = 12`. | `GateA_W5_07_v2.rejects_astra_scalar_and_repeated_packets` ([L510](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L510)) + `stub_satisfier_check` ([L1019](GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean#L1019)). |
| **11** | `Probe08.lean` ([L1110](../gateb_c3r_and_gatea_review_astra.md#L1110)) | **`W5-08` Exploits (`boolModel` / `same_lattice_opposite_answers`, `sphere_core`, `log_height_probe`):** (a) `NonAffineK3ADEGeometricModel Bool` allowed arbitrary `0` vs `0/1` metrics on a 2-point set reusing the same lattice; (b) `sphere_core` didn't need `IsCompact S` or `ContinuousOn`; (c) `Target_W5_08_LogarithmicSpecialToHyperbolic` conflated geometric zero-distance with `LogarithmicHeights.Special → Hyperbolic`. | (a) `HolomorphicDiscChain` ([GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean:78](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L78)), `kobayashiDiscPseudodist` ([L102](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L102)), `IntrinsicSmoothLocusZeroDist` ([L126](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L126)), `NonAffineK3ADEComplexModel` ([L321](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L321)); (b) uniform gap `(∃ δ > 0, ∀ y ∈ S, δ ≤ d x y) → GeneralType` ([L393](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L393)); (c) direct `BombieriLangHeights` `Chain` / `HyperbolicModulo` / `Brody.cone` bridge ([L222-266](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L222), [L407](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L407)). | `holomorphicDisc_into_pair_const` ([L427](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L427)), `rejects_astra_two_point_discrete_countermodel` ([L498](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L498)), `kobayashiDiscPseudodist_eq_zero_of_entireCurve` ([L178](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L178)), `not_archiveHyperbolicModulo_of_nonradial_entireCurve` ([L252](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L252)). |
| **12** | `ProbeLattice.lean` ([L1227](../gateb_c3r_and_gatea_review_astra.md#L1227)) | **`W5-08` Exploit (`badSignature` / `two_positive_directions`):** `M = diag(2, 2, -2)` inhabited `NonAffineK3ADELatticeSpec` with two orthogonal positive directions (`e₀² = 2, e₁² = 2, e₀ · e₁ = 0`), violating the Hodge Index Theorem on `NS(S)`. | `hhodge_index : ∀ v ≠ 0, latticePairing nsMatrix H v = 0 → latticePairing nsMatrix v v < 0` added to `NonAffineK3ADELatticeSpec` ([L297-299](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L297)) and `DisconnectedE8WeakDelPezzoSpec` ([L344-346](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L344)). | `GateA_W5_08_v2.rejects_astra_two_positive_directions_lattice` ([L547](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L547)). |
| **13** | `ProbeLimits.lean` ([L1273](../gateb_c3r_and_gatea_review_astra.md#L1273)) | Boundary & faithfulness checks (`r9_forces_finite`, `genus_reducible_controls`): confirmed `Target_W5_08_FullArrow_R8`, `Target_W5_08_FullArrow_R9`, and `Target_W5_08_UnconditionalPlaneGenus` are faithful archive targets. | Preserved verbatim in `GateA_W5_08_v2` at [L364-376](GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean#L364). | Exact archive target types preserved unchanged. |

---

## 3. Exact Pinned Lean `4.34.1` Compile, `#print axioms`, `leanchecker -v` & Stored-Declaration Scan Logs

### 3.1 `W5-05` v2 — `GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean`
```text
$ python3 tools/lean_4341_toolkit.py compile attacks/wave-05/gate_a_stubs/GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean
Ensuring precompiled unmodified statements_only .oleans: ['AbcInequalityRelative', 'EffectiveMordellSharp', 'EffectiveRoth']
COMPILED CLEANLY (exit 0, 0 warnings, 8.10s). Auditing axioms...
AXIOM AUDIT: 11 theorems, exit=0, nonstandard=0, tag=[lean-direct] (3.53s)

# leanchecker -v & full kernel environment scan:
leanchecker -v GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2: rc=0
GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2: total_decls=239, total_thms_incl_private=125, nonstandard_axioms=0

# axioms.log:
'GateA_W5_05_v2.cubic_root_ne_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound_ge_q0' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.multiOrbitCubicSystem_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.coverSavingMechanism_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.rejects_astra_zero_denom_rational_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.rejects_astra_cubic_cheat_t_t_plus_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.rejects_astra_cover_exploits' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.stub_satisfier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.stub_falsifier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_05_v2.exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.2 `W5-07` v2 — `GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean`
```text
$ python3 tools/lean_4341_toolkit.py compile attacks/wave-05/gate_a_stubs/GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean
Ensuring precompiled unmodified statements_only .oleans: ['ArtinHolomorphy', 'ExtendedRiemannHypothesis']
COMPILED CLEANLY (exit 0, 0 warnings, 27.11s). Auditing axioms...
AXIOM AUDIT: 9 theorems, exit=0, nonstandard=0, tag=[lean-direct] (3.72s)

# leanchecker -v & full kernel environment scan:
leanchecker -v GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2: rc=0
GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2: total_decls=407, total_thms_incl_private=249, nonstandard_axioms=0

# axioms.log:
'GateA_W5_07_v2.primeWeightedTwistSum_eq_prime_filter_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.rejects_astra_composite_and_zero_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.rejects_astra_scalar_and_repeated_packets' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.rejects_astra_empty_and_unit_twist_systems' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.rejects_astra_blind_pole_detector' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.stub_satisfier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.stub_falsifier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_07_v2.exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.3 `W5-08` v2 — `GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean`
```text
$ python3 tools/lean_4341_toolkit.py compile attacks/wave-05/gate_a_stubs/GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean
Ensuring precompiled unmodified statements_only .oleans: ['MordellPlaneCurves', 'EffectiveMordell', 'UniformBombieriLang', 'UniformMordellCount', 'BombieriLangHeights']
COMPILED CLEANLY (exit 0, 0 warnings, 27.25s). Auditing axioms...
AXIOM AUDIT: 13 theorems, exit=0, nonstandard=0, tag=[lean-direct] (3.68s)

# leanchecker -v & full kernel environment scan:
leanchecker -v GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2: rc=0
GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2: total_decls=139, total_thms_incl_private=64, nonstandard_axioms=0

# axioms.log:
'GateA_W5_08_v2.holomorphicDiscChain_length_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.kobayashiDiscPseudodist_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.kobayashiDiscPseudodist_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.kobayashiDiscPseudodist_eq_zero_of_entireCurve' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.archiveChain_of_entireCurve' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.not_archiveHyperbolicModulo_of_nonradial_entireCurve' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.holomorphicDisc_into_pair_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.rejects_astra_two_point_discrete_countermodel' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.rejects_astra_two_positive_directions_lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.stub_falsifier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.stub_satisfier_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'GateA_W5_08_v2.exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Locked Target `theorem` Signatures & Gate-B Verification Commands (`GPT-6-Pro` Wave 5)

### Mandatory Dispatch Compliance Clause
1. Place the unmodified `statements_only/*.lean` files and the slot's frozen `GateA_W5_0*_Spec_v2.lean` stub in your Lean `4.34.1` project and `import GateA_W5_0*_Spec_v2` directly (or include the exact `namespace GateA_W5_0*_v2 ... end GateA_W5_0*_v2` block **byte-for-byte unchanged**).
2. **ZERO edits** to any `def`, `inductive`, or `structure` inside `GateA_W5_05_v2`, `GateA_W5_07_v2`, or `GateA_W5_08_v2` are permitted.
3. **Zero `sorryAx` and zero custom axioms:** Never reference `*.statement`; take archive `*.Statement` propositions only as explicit hypotheses where specified below.

---

### 4.1 Slot `W5-05` v2 (`GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2.lean`)

#### Mandatory Core Theorems:
```lean
import GateA_W5_05_Front1_Cubic_SlopeOne_Spec_v2

/-- 1. Hardened single-orbit degree/contact floor `3h ≤ ∑ rᵢ dᵢ` (with nonzero denominators) AND
direct specialization of unmodified `EffectiveRoth.Statement` to `plasticCubicPoly`. -/
theorem w5_05_singleOrbit_and_archive_roth :
    GateA_W5_05_v2.Target_W5_05_SingleOrbitAndArchiveRoth

/-- 2. Exact fixed-slope vs `SlopeOneExplicit`/`SlopeTwoExplicit` real envelope gap, full number-field
Tame Radical–Discriminant Conservation Floor (`B88`), zero-cover `Siegel` fixed-slope `abc` bridge
(`B89`: `ZeroCoverSiegelFixedSlopeAbc`), and symmetric-slope cover obstruction. -/
theorem w5_05_cover_conservation_and_slope_gap :
    GateA_W5_05_v2.Target_W5_05_CoverConservationAndSlopeGap
```

#### Breakthrough & Named Admissible Obstruction Target Signatures (each has its own checked signature):
```lean
/-- Option B₁ (Plastic cubic breakthrough below `3 - 1 / (2^26 * 3^54)`): -/
theorem w5_05_plastic_cubic_breakthrough :
    GateA_W5_05_v2.Target_W5_05_PlasticCubicBreakthrough

/-- Option B₂ (Pure cubic `∛2` breakthrough below `24321 / 10000`): -/
theorem w5_05_pure_cubic_breakthrough :
    GateA_W5_05_v2.Target_W5_05_PureCubicBreakthrough

/-- Option D (Non-circular number-field cover transfer from `EffectiveMordellSharp.Statement` to slope `1 + 1/(t+1)`): -/
theorem w5_05_cover_slope_one_transfer :
    GateA_W5_05_v2.Target_W5_05_CoverSlopeOneTransfer

/-- Option E (Named sharp obstruction: any bivariate `P ∈ ℤ[X₀, X₁]` with `¬ IsDivisibleByLinearDiff P`
vanishing to isotropic order `h` at an irreducible cubic root `(f, γ)` satisfies `3 * h ≤ r₀ + r₁`): -/
theorem w5_05_isotropic_bivariate_obstruction :
    GateA_W5_05_v2.Target_W5_05_IsotropicBivariateObstruction
```

#### Gate-B Verification Command (`W5-05` v2):
```bash
python3 tools/lean_4341_toolkit.py compile <returned_w5_05.lean> \
  --expect-theorem "w5_05_singleOrbit_and_archive_roth : GateA_W5_05_v2.Target_W5_05_SingleOrbitAndArchiveRoth" \
  --expect-theorem "w5_05_cover_conservation_and_slope_gap : GateA_W5_05_v2.Target_W5_05_CoverConservationAndSlopeGap"
# Plus --expect-theorem on whichever breakthrough/obstruction signature (B₁ / B₂ / D / E) the submission claims!
```

---

### 4.2 Slot `W5-07` v2 (`GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2.lean`)

#### Mandatory Core Theorems:
```lean
import GateA_W5_07_Front3_Artin_Reciprocity_Spec_v2

/-- 1. Unconditional GRH-free `F₁₂` principal-ideal reciprocity deduction (`[𝔭_p] = [𝔭_q]` in `Cl(F₁₂)`
and refutation of degree-12 constant-term-1 `SpectrumFlipSeparatesPair` flips). -/
theorem w5_07_grhFree_f12_reciprocity :
    GateA_W5_07_v2.Target_W5_07_GRHFreeF12Reciprocity

/-- 2. Two-way `(H5_rel)` ↔ `(H5_abs)` unit transfer on non-empty multiplicity-growing `DegreeThreeTwistSystem`s,
unboundedness of `InShiftedCoprimeFamily`, explicit finite-cutoff vs absolute `(H5)` separation witness
for every `Q_max`, and full `offCenterFEFactor` properties (including `offCenterFEFactor 2 ≠ 0`). -/
theorem w5_07_converse_and_twin_boundary :
    GateA_W5_07_v2.Target_W5_07_ConverseAndTwinBoundary

/-- 3. Direct archive bridge from `ExtendedRiemannHypothesis.Statement` & `ArtinHolomorphy.Statement`
(deriving global `f_J s = f_R s * f_chi3 s` on `1 < s.re` for archive-backed `PacketDecomp`), PLUS
explicit construction of hardened `PacketDecomp` (`Q_pkt ≠ R_pkt`) and calibrated `QuotientPoleDetectorSpec 2 1`. -/
theorem w5_07_archive_erh_and_artin_bridge :
    GateA_W5_07_v2.Target_W5_07_ArchiveERHAndArtinBridge
```

#### Gate-B Verification Command (`W5-07` v2):
```bash
python3 tools/lean_4341_toolkit.py compile <returned_w5_07.lean> \
  --expect-theorem "w5_07_grhFree_f12_reciprocity : GateA_W5_07_v2.Target_W5_07_GRHFreeF12Reciprocity" \
  --expect-theorem "w5_07_converse_and_twin_boundary : GateA_W5_07_v2.Target_W5_07_ConverseAndTwinBoundary" \
  --expect-theorem "w5_07_archive_erh_and_artin_bridge : GateA_W5_07_v2.Target_W5_07_ArchiveERHAndArtinBridge"
```

---

### 4.3 Slot `W5-08` v2 (`GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2.lean`)

#### Mandatory `[lean-direct]` Archive Arrows & Intrinsic Holomorphic-Chain Geometry Theorems:
```lean
import GateA_W5_08_Geom_K3ADE_And_R8R9_Spec_v2

/-- 1. Unconditional `PlaneGenus` equivalence over `AlgebraicClosure ℚ` (`EffectiveMordell.lean` L101). -/
theorem w5_08_unconditional_planeGenus :
    EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus

/-- 2. Full-file `[lean-direct]` archive arrow `R8` (`B76`):
`MordellPlaneCurves.Statement → EffectiveMordell.Statement`. -/
theorem mordellPlaneCurves_implies_effectiveMordell :
    MordellPlaneCurves.Statement → EffectiveMordell.Statement

/-- 3. Full-file `[lean-direct]` cross-cluster archive arrow `R9` (`B77`):
`UniformBombieriLang.Statement → UniformMordellCount.Statement`. -/
theorem uniformBombieriLang_implies_uniformMordellCount :
    UniformBombieriLang.Statement → UniformMordellCount.Statement

/-- 4. Hardened compact sphere-exit uniform-gap theorem (`IsCompact S` + `ContinuousOn` essential),
intrinsic holomorphic-disc-chain `IntrinsicSmoothLocusZeroDist puncturedC2` + direct archive
`¬ BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo puncturedC2 ∅`, and exact `307 / 65,228`
Kummer orbifold deletion counts in `𝔽₂⁴`. -/
theorem w5_08_leakFree_zeroDist_and_kummer_count :
    GateA_W5_08_v2.Target_W5_08_LeakFreeZeroDistAndKummerCount

/-- 5. Direct `BombieriLangHeights` `Brody.cone` non-radial entire-curve obstruction to `HyperbolicModulo`. -/
theorem w5_08_archive_cone_entireCurve_obstruction :
    GateA_W5_08_v2.Target_W5_08_ArchiveConeEntireCurveObstruction
```

#### Gate-B Verification Command (`W5-08` v2):
```bash
python3 tools/lean_4341_toolkit.py compile <returned_w5_08.lean> \
  --expect-theorem "w5_08_unconditional_planeGenus : EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus" \
  --expect-theorem "mordellPlaneCurves_implies_effectiveMordell : MordellPlaneCurves.Statement → EffectiveMordell.Statement" \
  --expect-theorem "uniformBombieriLang_implies_uniformMordellCount : UniformBombieriLang.Statement → UniformMordellCount.Statement" \
  --expect-theorem "w5_08_leakFree_zeroDist_and_kummer_count : GateA_W5_08_v2.Target_W5_08_LeakFreeZeroDistAndKummerCount" \
  --expect-theorem "w5_08_archive_cone_entireCurve_obstruction : GateA_W5_08_v2.Target_W5_08_ArchiveConeEntireCurveObstruction"
```
