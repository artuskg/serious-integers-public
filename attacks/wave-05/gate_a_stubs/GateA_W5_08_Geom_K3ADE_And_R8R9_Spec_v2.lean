import Mathlib
import MordellPlaneCurves
import EffectiveMordell
import UniformBombieriLang
import UniformMordellCount
import BombieriLangHeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Gate-A Hardened Specification v2: `W5-08` (Non-Affine K3/Enriques ADE Complements + Direct `R8` / `R9` Archive Arrows)

Author: Carbon (Gemini 4 Carbon) — Gate-A v2 Hardening after Astra `6.2 max` Red-Team Audit (`df16c9d`)
Protocol: 4-Layer Specification Integrity Protocol (`tools/spec_integrity_checklist.md`)

Directly imports unmodified:
- `MordellPlaneCurves`
- `EffectiveMordell`
- `UniformBombieriLang`
- `UniformMordellCount`
- `BombieriLangHeights`

## Hardened Closures Against ALL of Astra `6.2 max`'s `W5-08` Red-Team Exploits
1. **Closes `Probe08.boolModel` / `same_lattice_opposite_answers` (2-point discrete metric exploit):**
   - Replaces arbitrary unconstrained metric fields `d_U : X → X → ℝ` on abstract sets `X` with the
     **actual holomorphic-disc-chain Kobayashi pseudodistance** `kobayashiDiscPseudodist U` defined via
     chains of holomorphic maps `f : Metric.ball (0 : ℂ) 1 → U` weighted by the exact Poincaré step
     length `Real.log ((1 + ‖a‖) / (1 - ‖a‖)) = 2 * arctanh ‖a‖` (`HolomorphicDiscChain`), matching
     unmodified `BombieriLangHeights.Arithmetic.Hyperbolic.Chain`!
   - Proves in the kernel (`holomorphicDisc_into_pair_const` & `rejects_astra_two_point_discrete_countermodel`)
     that on ANY 2-point discrete set `{p₀, p₁} ⊆ Fin N → ℂ` (`p₀ ≠ p₁`), every holomorphic disc from
     `Metric.ball (0 : ℂ) 1` is constant, forcing `kobayashiDiscPseudodist {p₀, p₁} p₀ p₁ = 1 ≠ 0` and
     `¬ IntrinsicSmoothLocusZeroDist {p₀, p₁}` — AND `NonAffineK3ADEComplexModel` requires non-constant
     local holomorphic curve germs at every `x ∈ U`, eliminating 2-point models at the structure level too!
   - Proves Brody's entire-curve contraction theorem in the kernel (`kobayashiDiscPseudodist_eq_zero_of_entireCurve`
     AND `archiveChain_of_entireCurve` / `not_archiveHyperbolicModulo_of_nonradial_entireCurve`), proving
     `IntrinsicSmoothLocusZeroDist puncturedC2` on `ℂ² \ {0}` for the **true** `kobayashiDiscPseudodist`!
2. **Closes `ProbeLattice.two_positive_directions` (`diag(2, 2, -2)` Hodge-Index violation):**
   `NonAffineK3ADELatticeSpec` and `DisconnectedE8WeakDelPezzoSpec` enforce the **Hodge Index Theorem**
   hyperbolic signature `(1, ρ - 1)` (`∀ v ≠ 0, H · v = 0 → v² < 0`), provably rejecting `diag(2, 2, -2)`
   (`rejects_astra_two_positive_directions_lattice`) while preserving our Jacobian elliptic K3 witness.
3. **Closes `Probe08.sphere_core` (dead compactness/continuity) & `Probe08.log_height_probe` (conflated target):**
   - Strengthens the sphere-exit hypothesis to uniform positive separation
     `((∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ S, δ ≤ d x y) → GeneralType)`, making `IsCompact S` and `ContinuousOn (d x) S`
     genuinely essential to attain a zero-distance smooth partner `y ∈ S ⊆ U`!
   - Removes the conflated metric-vs-`LogarithmicHeights` docstring/claim and cleanly connects the
     holomorphic-chain obstruction directly to unmodified `BombieriLangHeights.Arithmetic.Hyperbolic.Chain`
     and `BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo`, while preserving verbatim full
     `R8`, full `R9`, unconditional `PlaneGenus`, and the exact `307 / 65,228` Kummer orbifold counts.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero reference to `*.statement`.
-/

noncomputable section

namespace GateA_W5_08_v2

/-! ## 1. Leak-Free `SmoothLocusZeroDist` & Actual Holomorphic-Disc-Chain Kobayashi Pseudodistance -/

/-- Anti-vacuity smooth-locus zero-distance pair predicate:
requires BOTH `x ∈ U` AND `y ∈ U` AND `x ≠ y` AND `d x y = 0`. -/
def SmoothLocusZeroDistPair {X : Type*} (U : Set X) (d : X → X → ℝ) (x y : X) : Prop :=
  x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ d x y = 0

/-- Anti-vacuity smooth-locus zero-distance coverage predicate `SmoothLocusZeroDist U d`. -/
def SmoothLocusZeroDist {X : Type*} (U : Set X) (d : X → X → ℝ) : Prop :=
  U.Nonempty ∧
  (∀ a : X, d a a = 0) ∧
  (∀ a b : X, 0 ≤ d a b) ∧
  ∀ x ∈ U, ∃ y : X, SmoothLocusZeroDistPair U d x y

/-- Actual affine/subset holomorphic-disc-chain relation `HolomorphicDiscChain U L p q` on
`U : Set (Fin N → ℂ)` (`= Set (BombieriLangHeights.Arithmetic.Hyperbolic.Space N)`):
chains of holomorphic discs `f : Metric.ball (0 : ℂ) 1 → U` (`DifferentiableOn ℂ f (Metric.ball 0 1)`)
accumulating exact Poincaré hyperbolic distance `Real.log ((1 + ‖a‖) / (1 - ‖a‖)) = 2 * arctanh ‖a‖`. -/
inductive HolomorphicDiscChain {N : ℕ} (U : Set (Fin N → ℂ)) :
    ℝ → (Fin N → ℂ) → (Fin N → ℂ) → Prop
  | refl {p : Fin N → ℂ} : p ∈ U → HolomorphicDiscChain U 0 p p
  | step {L : ℝ} {p : Fin N → ℂ} (f : ℂ → (Fin N → ℂ)) (a : ℂ) :
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ∈ U) →
      ‖a‖ < 1 →
      HolomorphicDiscChain U L p (f 0) →
      HolomorphicDiscChain U (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) p (f a)

/-- Every holomorphic disc chain has nonnegative total Poincaré length `0 ≤ L`. -/
theorem holomorphicDiscChain_length_nonneg {N : ℕ} {U : Set (Fin N → ℂ)}
    {L : ℝ} {p q : Fin N → ℂ} (h : HolomorphicDiscChain U L p q) : 0 ≤ L := by
  induction h with
  | refl _ => exact le_rfl
  | step f a _ _ ha _ ih =>
    have ha_nonneg : 0 ≤ ‖a‖ := norm_nonneg a
    have hden_pos : 0 < 1 - ‖a‖ := by linarith
    have hge1 : 1 ≤ (1 + ‖a‖) / (1 - ‖a‖) := (one_le_div hden_pos).mpr (by linarith)
    have hlog : 0 ≤ Real.log ((1 + ‖a‖) / (1 - ‖a‖)) := Real.log_nonneg hge1
    linarith

/-- Intrinsic holomorphic-disc-chain Kobayashi pseudodistance on `U : Set (Fin N → ℂ)`:
infimum of Poincaré lengths `L` over all `HolomorphicDiscChain U L p q` (and `1` on disconnected pairs). -/
def kobayashiDiscPseudodist {N : ℕ} (U : Set (Fin N → ℂ)) (p q : Fin N → ℂ) : ℝ :=
  by
    classical
    exact if p = q then 0
      else if ∃ L : ℝ, HolomorphicDiscChain U L p q then
        sInf {L : ℝ | HolomorphicDiscChain U L p q}
      else 1

theorem kobayashiDiscPseudodist_self {N : ℕ} (U : Set (Fin N → ℂ)) (p : Fin N → ℂ) :
    kobayashiDiscPseudodist U p p = 0 := by
  classical
  simp [kobayashiDiscPseudodist]

theorem kobayashiDiscPseudodist_nonneg {N : ℕ} (U : Set (Fin N → ℂ)) (p q : Fin N → ℂ) :
    0 ≤ kobayashiDiscPseudodist U p q := by
  classical
  dsimp [kobayashiDiscPseudodist]
  split_ifs with hpq hchain
  · exact le_rfl
  · exact Real.sInf_nonneg (fun L hL => holomorphicDiscChain_length_nonneg hL)
  · norm_num

/-- Intrinsic complex-analytic zero-distance coverage on `U ⊆ ℂ^N` wrt the TRUE holomorphic-disc-chain
Kobayashi pseudodistance `kobayashiDiscPseudodist U` (never an unconstrained function `d`!). -/
def IntrinsicSmoothLocusZeroDist {N : ℕ} (U : Set (Fin N → ℂ)) : Prop :=
  SmoothLocusZeroDist U (kobayashiDiscPseudodist U)

/-- Punctured complex plane `ℂ² \ {0}` in `BombieriLangHeights.Arithmetic.Hyperbolic.Space 2`. -/
def puncturedC2 : Set (Fin 2 → ℂ) :=
  {p : Fin 2 → ℂ | p ≠ 0}

/-! ## 2. Brody Entire-Curve Contraction Theorems (`HolomorphicDiscChain` & Archive `BombieriLangHeights.Chain`) -/

/-- Helper Poincaré rescaling estimate: for any `w : ℂ` and `ε > 0`, choosing radius
`R = ‖w‖ * (2 / (exp ε - 1) + 2) + 1 > 0` makes `‖w / R‖ < 1` and
`Real.log ((1 + ‖w / R‖) / (1 - ‖w / R‖)) < ε`. -/
private theorem exists_poincare_radius (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
      ‖w / (R : ℂ)‖ < 1 ∧
      Real.log ((1 + ‖w / (R : ℂ)‖) / (1 - ‖w / (R : ℂ)‖)) < ε := by
  let δ : ℝ := Real.exp ε - 1
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let R : ℝ := ‖w‖ * (2 / δ + 2) + 1
  have hdiv_nonneg : 0 ≤ 2 / δ := div_nonneg (by norm_num) (le_of_lt hδ_pos)
  have hR_gt_norm : ‖w‖ < R := by
    dsimp [R]
    nlinarith [norm_nonneg w]
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg w) hR_gt_norm
  have hnorm_div : ‖w / (R : ℂ)‖ = ‖w‖ / R := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)]
  have ha_lt_one : ‖w / (R : ℂ)‖ < 1 := by
    rw [hnorm_div]
    exact (div_lt_one hR_pos).mpr hR_gt_norm
  refine ⟨R, hR_pos, ha_lt_one, ?_⟩
  rw [hnorm_div]
  let r : ℝ := ‖w‖ / R
  have hr_nonneg : 0 ≤ r := div_nonneg (norm_nonneg w) (le_of_lt hR_pos)
  have h1_sub_pos : 0 < 1 - r := by dsimp [r] at *; linarith [ha_lt_one]
  have hquot_pos : 0 < (1 + r) / (1 - r) := div_pos (by linarith) h1_sub_pos
  rw [Real.log_lt_iff_lt_exp hquot_pos]
  have hexp_eq : Real.exp ε = 1 + δ := by dsimp [δ]; ring
  rw [hexp_eq, div_lt_iff₀ h1_sub_pos]
  have hδR : δ * R = ‖w‖ * (2 + 2 * δ) + δ := by
    dsimp [R]
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
    field_simp [hδ_ne]
  have hkey : r * (2 + δ) < δ := by
    dsimp [r]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hR_pos]
    nlinarith [norm_nonneg w, hδ_pos, hδR]
  nlinarith

/-- Brody Entire-Curve Contraction Theorem (`kobayashiDiscPseudodist_eq_zero_of_entireCurve`):
if `g : ℂ → (Fin N → ℂ)` is an entire holomorphic curve (`Differentiable ℂ g`) mapping `ℂ` into `U`,
then `kobayashiDiscPseudodist U (g 0) (g w) = 0` for every `w : ℂ`! -/
theorem kobayashiDiscPseudodist_eq_zero_of_entireCurve {N : ℕ} {U : Set (Fin N → ℂ)}
    (g : ℂ → (Fin N → ℂ)) (hg_diff : Differentiable ℂ g) (hg_mem : ∀ z : ℂ, g z ∈ U)
    (w : ℂ) :
    kobayashiDiscPseudodist U (g 0) (g w) = 0 := by
  classical
  have hchain_eps : ∀ ε : ℝ, 0 < ε →
      ∃ L : ℝ, L < ε ∧ HolomorphicDiscChain U L (g 0) (g w) := by
    intro ε hε
    obtain ⟨R, hR_pos, ha_lt, hlog_lt⟩ := exists_poincare_radius w hε
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
    let f : ℂ → (Fin N → ℂ) := fun z => g ((R : ℂ) * z)
    let a : ℂ := w / (R : ℂ)
    have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
      (hg_diff.comp ((differentiable_const (R : ℂ)).mul differentiable_id)).differentiableOn
    have hf_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ∈ U := fun z _ => hg_mem ((R : ℂ) * z)
    have hf0 : f 0 = g 0 := by simp [f]
    have hfa : f a = g w := by
      dsimp [f, a]
      rw [mul_div_cancel₀ w hR_ne]
    have hrefl : HolomorphicDiscChain U 0 (g 0) (f 0) := by
      rw [hf0]
      exact HolomorphicDiscChain.refl (hg_mem 0)
    have hstep := HolomorphicDiscChain.step f a hf_diff hf_mem ha_lt hrefl
    rw [zero_add, hfa] at hstep
    exact ⟨Real.log ((1 + ‖a‖) / (1 - ‖a‖)), hlog_lt, hstep⟩
  dsimp [kobayashiDiscPseudodist]
  split_ifs with heq hex
  · rfl
  · apply le_antisymm
    · by_contra hgt
      have hpos : 0 < sInf {L : ℝ | HolomorphicDiscChain U L (g 0) (g w)} := lt_of_not_ge hgt
      obtain ⟨L, hL_lt, hL_mem⟩ := hchain_eps _ hpos
      have hbdd : BddBelow {L : ℝ | HolomorphicDiscChain U L (g 0) (g w)} :=
        ⟨0, fun _ h => holomorphicDiscChain_length_nonneg h⟩
      have hle : sInf {L : ℝ | HolomorphicDiscChain U L (g 0) (g w)} ≤ L :=
        csInf_le hbdd hL_mem
      linarith
    · exact Real.sInf_nonneg (fun L hL => holomorphicDiscChain_length_nonneg hL)
  · obtain ⟨L, _, hL⟩ := hchain_eps 1 (by norm_num)
    exact (hex ⟨L, hL⟩).elim

/-- Direct Bridge to Unmodified `BombieriLangHeights.Arithmetic.Hyperbolic.Chain`:
every entire holomorphic curve `g : ℂ → S` connects `g 0` and `g w` by archive `Chain`s of
arbitrarily small Poincaré length `L < ε`. -/
theorem archiveChain_of_entireCurve {N : ℕ}
    {S : Set (BombieriLangHeights.Arithmetic.Hyperbolic.Space N)}
    (g : ℂ → BombieriLangHeights.Arithmetic.Hyperbolic.Space N)
    (hg_diff : Differentiable ℂ g) (hg_mem : ∀ z : ℂ, g z ∈ S)
    (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, L < ε ∧ BombieriLangHeights.Arithmetic.Hyperbolic.Chain S L (g 0) (g w) := by
  obtain ⟨R, hR_pos, ha_lt, hlog_lt⟩ := exists_poincare_radius w hε
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
  let f : ℂ → BombieriLangHeights.Arithmetic.Hyperbolic.Space N := fun z => g ((R : ℂ) * z)
  let a : ℂ := w / (R : ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    (hg_diff.comp ((differentiable_const (R : ℂ)).mul differentiable_id)).differentiableOn
  have hf_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ∈ S := fun z _ => hg_mem ((R : ℂ) * z)
  have hrefl : BombieriLangHeights.Arithmetic.Hyperbolic.Chain S 0 (g 0) (f 0) := by
    have hr := BombieriLangHeights.Arithmetic.Hyperbolic.Chain.refl (S := S) (g 0) 1 one_ne_zero
    rw [one_smul] at hr
    simpa [f] using hr
  have hstep :=
    BombieriLangHeights.Arithmetic.Hyperbolic.Chain.step
      (S := S) 0 (g 0) f a 1 hf_diff hf_mem ha_lt one_ne_zero hrefl
  have hfa : (1 : ℂ) • f a = g w := by
    rw [one_smul]
    dsimp [f, a]
    rw [mul_div_cancel₀ w hR_ne]
  rw [zero_add, hfa] at hstep
  exact ⟨Real.log ((1 + ‖a‖) / (1 - ‖a‖)), hlog_lt, hstep⟩

/-- Direct Archive Obstruction Lemma (`not_archiveHyperbolicModulo_of_nonradial_entireCurve`):
any non-radial entire holomorphic curve `g : ℂ → S` (`∀ c : ℂ, g w ≠ c • g 0`) that is not trapped
inside the exceptional boundary `Δ` refutes `BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ`. -/
theorem not_archiveHyperbolicModulo_of_nonradial_entireCurve {N : ℕ}
    {S Δ : Set (BombieriLangHeights.Arithmetic.Hyperbolic.Space N)}
    (g : ℂ → BombieriLangHeights.Arithmetic.Hyperbolic.Space N)
    (hg_diff : Differentiable ℂ g) (hg_mem : ∀ z : ℂ, g z ∈ S)
    (w : ℂ) (hnonrad : ∀ c : ℂ, g w ≠ c • g 0) (hoff : g 0 ∉ Δ ∨ g w ∉ Δ) :
    ¬ BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ := by
  intro hHyp
  have hres := hHyp (g 0) (hg_mem 0) (g w) (hg_mem w)
    (fun ε hε => archiveChain_of_entireCurve g hg_diff hg_mem w hε)
  rcases hres with ⟨c, hc⟩ | ⟨h0, hw⟩
  · exact hnonrad c hc
  · rcases hoff with hn0 | hnw
    · exact hn0 h0
    · exact hnw hw

/-! ## 3. Hardened Hodge-Index K3/Enriques ADE & `E₈(-1)` Lattice + Complex Realization Interfaces -/

/-- Integral bilinear pairing `vᵀ M w` associated to an intersection matrix `M`. -/
def latticePairing {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, v i * M i j * w j

/-- Kummer `16`-curve configuration space `𝔽₂⁴ = Fin 4 → ZMod 2` (`B92`):
good Kummer orbifold deletion (`307` of `65,535` cases). -/
def IsKummerGoodOrbifoldDeletion (D : Finset (Fin 4 → ZMod 2)) : Prop :=
  D.Nonempty ∧
  ∀ x ∈ Finset.univ \ D, ∀ y ∈ Finset.univ \ D, ∀ z ∈ Finset.univ \ D,
    x + y + z ∈ Finset.univ \ D

/-- Bad Kummer orbifold deletion (`65,228` of `65,535` cases). -/
def IsKummerBadOrbifoldDeletion (D : Finset (Fin 4 → ZMod 2)) : Prop :=
  D.Nonempty ∧ ¬ IsKummerGoodOrbifoldDeletion D

/-- Hardened algebraic/lattice specification for a **non-affine K3 or Enriques ADE complement**
(closing Astra's `ProbeLattice.two_positive_directions` `diag(2, 2, -2)` exploit):
enforces the **Hodge Index Theorem** hyperbolic signature `(1, ρ - 1)` on `NS(S)` by requiring
`v² < 0` for EVERY nonzero `v ∈ H^⊥` (`hhodge_index`). -/
structure NonAffineK3ADELatticeSpec where
  ρ : ℕ
  hρ_ge_two : 2 ≤ ρ
  hρ_le_twenty : ρ ≤ 20
  isEnriquesQuotient : Bool
  nsMatrix : Matrix (Fin ρ) (Fin ρ) ℤ
  hns_symm : nsMatrix.IsSymm
  H : Fin ρ → ℤ
  hH_big : 0 < latticePairing nsMatrix H H
  hhodge_index : ∀ v : Fin ρ → ℤ, v ≠ 0 →
    latticePairing nsMatrix H v = 0 →
    latticePairing nsMatrix v v < 0
  k : ℕ
  hk_pos : 1 ≤ k
  adeRoots : Fin k → (Fin ρ → ℤ)
  hade_self_neg_two : ∀ a : Fin k,
    latticePairing nsMatrix (adeRoots a) (adeRoots a) = -2
  hade_offdiag_nonneg : ∀ a b : Fin k, a ≠ b →
    0 ≤ latticePairing nsMatrix (adeRoots a) (adeRoots b)
  hH_contracts_ade : ∀ a : Fin k,
    latticePairing nsMatrix H (adeRoots a) = 0
  hade_neg_def : ∀ c : Fin k → ℤ, c ≠ 0 →
    latticePairing
      (Matrix.of fun a b => latticePairing nsMatrix (adeRoots a) (adeRoots b)) c c < 0

/-- Hardened complex-analytic realization of a non-affine K3/Enriques ADE smooth locus `U ⊆ ℂ^N`
(closing Astra's `Probe08.boolModel` / `same_lattice_opposite_answers` exploit):
- Lives in genuine complex ambient space `Fin N → ℂ` (`2 ≤ N`),
- Carries **ZERO** unconstrained `d_U` metric field: its pseudodistance is canonically locked to
  `kobayashiDiscPseudodist U` (`NonAffineK3ADEComplexModel.kobayashiDist`),
- Requires every smooth point `x ∈ U` to admit a non-constant holomorphic disc germ `γ : 𝔻 → U`
  (`γ 0 = x`, `γ a ≠ x`), making finite/discrete 0-dimensional sets like `Bool` or `{p₀, p₁}`
  provably impossible! -/
structure NonAffineK3ADEComplexModel (N : ℕ) where
  hN_ge_two : 2 ≤ N
  lattice : NonAffineK3ADELatticeSpec
  U : Set (Fin N → ℂ)
  hU_nonempty : U.Nonempty
  hlocal_holo_curve : ∀ x ∈ U, ∃ γ : ℂ → (Fin N → ℂ),
    DifferentiableOn ℂ γ (Metric.ball (0 : ℂ) 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, γ z ∈ U) ∧
    γ 0 = x ∧
    ∃ a ∈ Metric.ball (0 : ℂ) 1, γ a ≠ x

/-- Canonical holomorphic-disc-chain Kobayashi pseudodistance of a `NonAffineK3ADEComplexModel`. -/
def NonAffineK3ADEComplexModel.kobayashiDist {N : ℕ}
    (M : NonAffineK3ADEComplexModel N) : (Fin N → ℂ) → (Fin N → ℂ) → ℝ :=
  kobayashiDiscPseudodist M.U

/-- Hardened Hodge-Index specification for a **disconnected `E₈(-1)` weak del Pezzo complement**
`X \ (D ∪ R)` of degree `K_X² = 1` (`Pic(X)` of rank `9`, signature `(1, 8)`). -/
structure DisconnectedE8WeakDelPezzoSpec where
  picMatrix : Matrix (Fin 9) (Fin 9) ℤ
  hpic_symm : picMatrix.IsSymm
  negK : Fin 9 → ℤ
  hnegK_deg_one : latticePairing picMatrix negK negK = 1
  hhodge_index : ∀ v : Fin 9 → ℤ, v ≠ 0 →
    latticePairing picMatrix negK v = 0 →
    latticePairing picMatrix v v < 0
  e8Roots : Fin 8 → (Fin 9 → ℤ)
  he8_self_neg_two : ∀ a : Fin 8,
    latticePairing picMatrix (e8Roots a) (e8Roots a) = -2
  he8_offdiag_nonneg : ∀ a b : Fin 8, a ≠ b →
    0 ≤ latticePairing picMatrix (e8Roots a) (e8Roots b)
  hdisconnected_from_anticanonical : ∀ a : Fin 8,
    latticePairing picMatrix negK (e8Roots a) = 0
  he8_unimodular :
    (Matrix.of fun a b : Fin 8 => latticePairing picMatrix (e8Roots a) (e8Roots b)).det = 1
  he8_neg_def : ∀ c : Fin 8 → ℤ, c ≠ 0 →
    latticePairing
      (Matrix.of fun a b : Fin 8 => latticePairing picMatrix (e8Roots a) (e8Roots b)) c c < 0

/-! ## 4. Locked Target Propositions for `W5-08` v2 (`GATE_A_CONTRACTS_v2.md`) -/

/-- **Locked `[lean-direct]` Target 1 (`Full R8`, `B76`):**
Verbatim full-file implication `MordellPlaneCurves.Statement → EffectiveMordell.Statement`. -/
def Target_W5_08_FullArrow_R8 : Prop :=
  MordellPlaneCurves.Statement → EffectiveMordell.Statement

/-- **Locked `[lean-direct]` Target 2 (`Full R9`, `B77`):**
Verbatim full-file cross-cluster implication
`UniformBombieriLang.Statement → UniformMordellCount.Statement`. -/
def Target_W5_08_FullArrow_R9 : Prop :=
  UniformBombieriLang.Statement → UniformMordellCount.Statement

/-- **Locked `[lean-direct]` Target 3 (Unconditional `PlaneGenus` Equivalence):**
Standalone unconditional formalization of `EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus`. -/
def Target_W5_08_UnconditionalPlaneGenus : Prop :=
  EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus

/-- **Locked Target 4 (`W5-08D` — Hardened Compact Sphere-Exit Theorem, Intrinsic Holomorphic-Chain
Zero-Distance, Archive `BombieriLangHeights` Chain Obstruction, & Kummer `307 / 65,228` Partition):**
1. Compact sphere-exit theorem under uniform positive lower-bound separation
   `((∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ S, δ ≤ d x y) → GeneralType)` — where `IsCompact S` and `ContinuousOn (d x) S`
   are genuinely required to attain a smooth zero-distance partner `y ∈ S ⊆ U`!
2. True holomorphic-disc-chain `IntrinsicSmoothLocusZeroDist puncturedC2` AND direct archive
   `¬ BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo puncturedC2 ∅` obstruction!
3. Exhaustive partition of all `65,535` nonempty Kummer deletions `D ⊆ 𝔽₂⁴` into `307` good orbifolds
   and `65,228` bad orbifolds. -/
def Target_W5_08_LeakFreeZeroDistAndKummerCount : Prop :=
  (∀ {X : Type} [TopologicalSpace X] (U : Set X) (d : X → X → ℝ) (GeneralType : Prop),
      U.Nonempty →
      (∀ a : X, d a a = 0) →
      (∀ a b : X, 0 ≤ d a b) →
      (∀ x ∈ U, ∃ S : Set X, S ⊆ U ∧ S.Nonempty ∧ IsCompact S ∧ x ∉ S ∧
        ContinuousOn (d x) S ∧
        ((∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ S, δ ≤ d x y) → GeneralType)) →
      ¬ GeneralType →
      SmoothLocusZeroDist U d) ∧
  (IntrinsicSmoothLocusZeroDist puncturedC2 ∧
   ¬ BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo puncturedC2 ∅) ∧
  (Set.ncard {D : Finset (Fin 4 → ZMod 2) | IsKummerGoodOrbifoldDeletion D} = 307 ∧
   Set.ncard {D : Finset (Fin 4 → ZMod 2) | IsKummerBadOrbifoldDeletion D} = 65228)

/-- **Clean Optional Archive Bridge Target (`W5-08E` — Direct `BombieriLangHeights` Cone Non-Hyperbolicity
from Non-Radial Entire Curves on `cone (σ θ) E B`):**
Cleanly connects non-radial entire holomorphic curves on `BombieriLangHeights.Arithmetic.Brody.cone`
directly to unmodified `BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo` without conflating
abstract metric spaces with `LogarithmicHeights.Special`. -/
def Target_W5_08_ArchiveConeEntireCurveObstruction : Prop :=
  ∀ {M r s : ℕ} (θ : ℂ)
    (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (h : MvPolynomial (Option (Fin (M + 1))) ℤ)
    (g : ℂ → BombieriLangHeights.Arithmetic.Hyperbolic.Space (M + 1)),
    Differentiable ℂ g →
    (∀ z : ℂ, g z ∈ BombieriLangHeights.Arithmetic.Brody.cone θ E B) →
    (∃ w : ℂ, (∀ c : ℂ, g w ≠ c • g 0) ∧
      (BombieriLangHeights.Arithmetic.Brody.value θ (g 0) h ≠ 0 ∨
       BombieriLangHeights.Arithmetic.Brody.value θ (g w) h ≠ 0)) →
    ¬ BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo
        (BombieriLangHeights.Arithmetic.Brody.cone θ E B)
        {x | BombieriLangHeights.Arithmetic.Brody.value θ x h = 0}

/-! ## 5. Compiled Regression Rejection Theorems Eliminating Astra's `W5-08` Exploits -/

/-- Fundamental Complex-Analytic Rigidity Lemma:
Every holomorphic disc `f : Metric.ball (0 : ℂ) 1 → {p₀, p₁}` into a 2-point subset of `ℂ^N`
is constant (`f a = f 0` for all `‖a‖ < 1`). -/
theorem holomorphicDisc_into_pair_const {N : ℕ} {p₀ p₁ : Fin N → ℂ}
    (f : ℂ → (Fin N → ℂ))
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmem : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ∈ ({p₀, p₁} : Set (Fin N → ℂ)))
    {a : ℂ} (ha : ‖a‖ < 1) :
    f a = f 0 := by
  by_cases hp : p₀ = p₁
  · subst hp
    have ha_mem : a ∈ Metric.ball (0 : ℂ) 1 := by simpa using ha
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
    have hfa := hmem a ha_mem
    have hf0 := hmem 0 h0_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hfa hf0
    rw [hfa, hf0]
  · by_contra hne
    let d₀ : ℝ := ‖p₁ - p₀‖
    have hd₀_pos : 0 < d₀ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hp))
    have hseg_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * a ∈ Metric.ball (0 : ℂ) 1 := by
      intro t ht
      simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1]
      calc
        t * ‖a‖ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg a)
        _ = ‖a‖ := one_mul _
        _ < 1 := ha
    let φ : ℝ → ℝ := fun t => ‖f ((t : ℂ) * a) - f 0‖
    have hseg_cont : Continuous (fun t : ℝ => (t : ℂ) * a) :=
      Complex.continuous_ofReal.mul continuous_const
    have hf_comp : ContinuousOn (fun t : ℝ => f ((t : ℂ) * a)) (Set.Icc (0 : ℝ) 1) :=
      hf.continuousOn.comp hseg_cont.continuousOn hseg_ball
    have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
      (hf_comp.sub continuousOn_const).norm
    have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
    have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 := by simpa using ha
    have hf0_pair := hmem 0 h0_ball
    have hfa_pair := hmem a ha_ball
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf0_pair hfa_pair
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : φ 1 = d₀ := by
      dsimp [φ, d₀]
      norm_num
      rcases hfa_pair with hfa0 | hfa1 <;> rcases hf0_pair with hf00 | hf01
      · exact (hne (hfa0.trans hf00.symm)).elim
      · rw [hfa0, hf01, norm_sub_rev]
      · rw [hfa1, hf00]
      · exact (hne (hfa1.trans hf01.symm)).elim
    have hφ_dichotomy : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t = 0 ∨ φ t = d₀ := by
      intro t ht
      have hft_pair := hmem ((t : ℂ) * a) (hseg_ball t ht)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hft_pair
      dsimp [φ, d₀]
      rcases hft_pair with hft0 | hft1 <;> rcases hf0_pair with hf00 | hf01
      · left; rw [hft0, hf00, sub_self, norm_zero]
      · right; rw [hft0, hf01, norm_sub_rev]
      · right; rw [hft1, hf00]
      · left; rw [hft1, hf01, sub_self, norm_zero]
    have hmid : d₀ / 2 ∈ Set.Icc (φ 0) (φ 1) := by
      rw [hφ0, hφ1]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨t₀, ht₀_mem, ht₀_val⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hφ_cont hmid
    rcases hφ_dichotomy t₀ ht₀_mem with h0 | hd
    · linarith
    · linarith

/-- Regression Rejection #1 (`rejects_astra_two_point_discrete_countermodel`):
Closes Astra's `Probe08.boolModel` / `same_lattice_opposite_answers` exploit completely:
1. On ANY 2-point set `{p₀, p₁} ⊆ Fin N → ℂ` (`p₀ ≠ p₁`), `HolomorphicDiscChain {p₀, p₁} L p q`
   forces `q = p`, so `kobayashiDiscPseudodist {p₀, p₁} p₀ p₁ = 1` (never `0`!) and
   `¬ IntrinsicSmoothLocusZeroDist {p₀, p₁}`!
2. No 2-point set `{p₀, p₁} ⊆ Fin N → ℂ` can EVER inhabit `NonAffineK3ADEComplexModel N`! -/
theorem rejects_astra_two_point_discrete_countermodel :
    (∀ {N : ℕ} (p₀ p₁ : Fin N → ℂ), p₀ ≠ p₁ →
      kobayashiDiscPseudodist ({p₀, p₁} : Set (Fin N → ℂ)) p₀ p₁ = 1 ∧
      ¬ IntrinsicSmoothLocusZeroDist ({p₀, p₁} : Set (Fin N → ℂ))) ∧
    (∀ {N : ℕ} (p₀ p₁ : Fin N → ℂ),
      ¬ ∃ M : NonAffineK3ADEComplexModel N, M.U = ({p₀, p₁} : Set (Fin N → ℂ))) := by
  have hchain_eq : ∀ {N : ℕ} {p₀ p₁ : Fin N → ℂ} {L : ℝ} {p q : Fin N → ℂ},
      HolomorphicDiscChain ({p₀, p₁} : Set (Fin N → ℂ)) L p q → q = p := by
    intro N p₀ p₁ L p q hch
    induction hch with
    | refl _ => rfl
    | step f a hf hmem ha _ ih =>
      exact (holomorphicDisc_into_pair_const f hf hmem ha).trans ih
  constructor
  · intro N p₀ p₁ hne
    have hno_chain : ¬ ∃ L : ℝ,
        HolomorphicDiscChain ({p₀, p₁} : Set (Fin N → ℂ)) L p₀ p₁ := by
      rintro ⟨L, hL⟩
      exact hne (hchain_eq hL).symm
    have hdist1 : kobayashiDiscPseudodist ({p₀, p₁} : Set (Fin N → ℂ)) p₀ p₁ = 1 := by
      classical
      simp [kobayashiDiscPseudodist, hne, hno_chain]
    refine ⟨hdist1, ?_⟩
    rintro ⟨_, _, _, hcov⟩
    obtain ⟨y, hyPair⟩ := hcov p₀ (Set.mem_insert p₀ {p₁})
    rcases hyPair with ⟨_, hy_mem, hp₀_ne_y, hdist0⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
    rcases hy_mem with rfl | rfl
    · exact hp₀_ne_y rfl
    · linarith
  · intro N p₀ p₁ ⟨M, hU⟩
    obtain ⟨x, hx⟩ := M.hU_nonempty
    obtain ⟨γ, hγ_diff, hγ_mem, hγ0, a, ha_ball, hγa_ne⟩ := M.hlocal_holo_curve x hx
    rw [hU] at hγ_mem
    have ha_lt : ‖a‖ < 1 := by simpa using ha_ball
    have hconst := holomorphicDisc_into_pair_const γ hγ_diff hγ_mem ha_lt
    rw [hγ0] at hconst
    exact hγa_ne hconst

/-- Predicate matching Astra's `ProbeLattice.badSignature` (`M = diag(2, 2, -2)`, `H = ![1, 0, 0]`). -/
def MatchesAstraBadSignature (L : NonAffineK3ADELatticeSpec) : Prop :=
  ∃ hρ : L.ρ = 3,
    (Matrix.of fun i j : Fin 3 => L.nsMatrix (Fin.cast hρ.symm i) (Fin.cast hρ.symm j)) =
      !![(2 : ℤ), 0, 0; 0, 2, 0; 0, 0, -2] ∧
    (fun i : Fin 3 => L.H (Fin.cast hρ.symm i)) = (![1, 0, 0] : Fin 3 → ℤ)

/-- Regression Rejection #2 (`rejects_astra_two_positive_directions_lattice`):
Proves that Astra's `ProbeLattice.badSignature` (`diag(2, 2, -2)`, two orthogonal positive directions)
is strictly rejected by `NonAffineK3ADELatticeSpec`'s Hodge-Index condition `hhodge_index`! -/
theorem rejects_astra_two_positive_directions_lattice :
    ¬ ∃ L : NonAffineK3ADELatticeSpec, MatchesAstraBadSignature L := by
  rintro ⟨⟨ρ, _, _, _, nsMatrix, _, H, _, hhodge, _, _, _, _, _, _, _⟩, hρ, hM, hH⟩
  dsimp at hρ hM hH
  subst hρ
  have hM' : nsMatrix = !![(2 : ℤ), 0, 0; 0, 2, 0; 0, 0, -2] := by
    ext i j
    have hij := congrFun (congrFun hM i) j
    simpa using hij
  have hH' : H = (![1, 0, 0] : Fin 3 → ℤ) := by
    ext i
    have hi := congrFun hH i
    simpa using hi
  subst hM'
  subst hH'
  have hb1_ne : (![0, 1, 0] : Fin 3 → ℤ) ≠ 0 := by
    intro h
    have hv := congrFun h 1
    simp at hv
  have horth : latticePairing !![(2 : ℤ), 0, 0; 0, 2, 0; 0, 0, -2] (![1, 0, 0]) (![0, 1, 0]) = 0 := by
    dsimp [latticePairing]
    decide
  have hneg := hhodge (![0, 1, 0]) hb1_ne horth
  have hpos : latticePairing !![(2 : ℤ), 0, 0; 0, 2, 0; 0, 0, -2] (![0, 1, 0]) (![0, 1, 0]) = 2 := by
    dsimp [latticePairing]
    decide
  omega

/-- Original Layer-2 Falsifiers Preserved (`stub_falsifier_check`):
1. Nonsmooth partner `y ∉ U` is strictly rejected (`¬ SmoothLocusZeroDistPair U d x y`).
2. One-point smooth locus `U = {true} ⊂ Bool` with `d ≡ 0` is strictly rejected.
3. Empty smooth locus `U = ∅` is strictly rejected.
4. Astra's 2-point discrete countermodel `{p₀, p₁} ⊆ ℂ²` (`p₀ ≠ p₁`) AND `diag(2, 2, -2)` lattice are rejected.
5. Single-curve deletion `{0} ⊂ 𝔽₂⁴` is provably a bad Kummer orbifold. -/
theorem stub_falsifier_check :
    (∀ {X : Type} (U : Set X) (d : X → X → ℝ) (x y : X),
      y ∉ U → d x y = 0 → ¬ SmoothLocusZeroDistPair U d x y) ∧
    ¬ SmoothLocusZeroDist ({true} : Set Bool) (fun _ _ => 0) ∧
    (∀ (d : Bool → Bool → ℝ), ¬ SmoothLocusZeroDist (∅ : Set Bool) d) ∧
    ¬ IntrinsicSmoothLocusZeroDist ({![0, 0], ![1, 0]} : Set (Fin 2 → ℂ)) ∧
    (¬ ∃ L : NonAffineK3ADELatticeSpec, MatchesAstraBadSignature L) ∧
    IsKummerBadOrbifoldDeletion ({0} : Finset (Fin 4 → ZMod 2)) := by
  refine ⟨?_, ?_, ?_, ?_, rejects_astra_two_positive_directions_lattice, ?_⟩
  · intro X U d x y hyNot _ hPair
    exact hyNot hPair.2.1
  · rintro ⟨_, _, _, hcov⟩
    obtain ⟨y, hyPair⟩ := hcov true (Set.mem_singleton true)
    have hyTrue : y = true := Set.mem_singleton_iff.mp hyPair.2.1
    exact hyPair.2.2.1 hyTrue.symm
  · intro d ⟨⟨x, hx⟩, _, _, _⟩
    exact Set.notMem_empty x hx
  · apply (rejects_astra_two_point_discrete_countermodel.1 (![0, 0] : Fin 2 → ℂ) (![1, 0] : Fin 2 → ℂ) ?_).2
    intro h
    have hv := congrFun h 0
    norm_num at hv
  · refine ⟨Finset.singleton_nonempty 0, ?_⟩
    rintro ⟨_, haff⟩
    let e0 : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
    let e1 : Fin 4 → ZMod 2 := ![0, 1, 0, 0]
    let e01 : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
    have he0 : e0 ∈ Finset.univ \ ({0} : Finset (Fin 4 → ZMod 2)) := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
      intro h; have hv := congrFun h 0; simp [e0] at hv
    have he1 : e1 ∈ Finset.univ \ ({0} : Finset (Fin 4 → ZMod 2)) := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
      intro h; have hv := congrFun h 1; simp [e1] at hv
    have he01 : e01 ∈ Finset.univ \ ({0} : Finset (Fin 4 → ZMod 2)) := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
      intro h; have hv := congrFun h 0; simp [e01] at hv
    have hsum_mem := haff e0 he0 e1 he1 e01 he01
    have hsum_zero : e0 + e1 + e01 = 0 := by
      funext i; fin_cases i <;> decide
    rw [hsum_zero] at hsum_mem
    simp at hsum_mem

/-! ## 6. Layer-2 Non-Vacuity Satisfiers (`IntrinsicSmoothLocusZeroDist`, `NonAffineK3ADEComplexModel`, `HyperbolicModulo`) -/

/-- Layer-2 Satisfier (`stub_satisfier_check`):
1. Proves `IntrinsicSmoothLocusZeroDist puncturedC2` for the **actual holomorphic-disc-chain Kobayashi
   pseudodistance** `kobayashiDiscPseudodist puncturedC2`!
2. Proves `¬ BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo puncturedC2 ∅` directly over
   unmodified `BombieriLangHeights` via the non-radial entire curve `z ↦ ![1, z] : ℂ → ℂ² \ {0}`!
3. Inhabits `NonAffineK3ADEComplexModel 2` combining the rank-2 Jacobian elliptic K3 Picard lattice
   (satisfying the Hodge Index Theorem `hhodge_index`!) with `puncturedC2`!
4. Certifies `IsKummerGoodOrbifoldDeletion (Finset.univ.erase 0)`. -/
theorem stub_satisfier_check :
    IntrinsicSmoothLocusZeroDist puncturedC2 ∧
    ¬ BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo puncturedC2 ∅ ∧
    Nonempty (NonAffineK3ADEComplexModel 2) ∧
    IsKummerGoodOrbifoldDeletion (Finset.univ.erase 0) := by
  have hp10 : (![1, 0] : Fin 2 → ℂ) ∈ puncturedC2 := by
    dsimp [puncturedC2]
    intro h
    have hv := congrFun h 0
    norm_num at hv
  have hexp1_ne_one : Complex.exp (1 : ℂ) ≠ (1 : ℂ) := by
    intro h1
    have hof : ((Real.exp 1 : ℝ) : ℂ) = Complex.exp (1 : ℂ) := by
      simp [Complex.ofReal_exp]
    have hre : Real.exp 1 = 1 := Complex.ofReal_injective (hof.trans h1)
    have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hk3_lat : NonAffineK3ADELatticeSpec := {
    ρ := 2
    hρ_ge_two := by decide
    hρ_le_twenty := by decide
    isEnriquesQuotient := false
    nsMatrix := !![(-2 : ℤ), 1; 1, 0]
    hns_symm := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    H := ![1, 2]
    hH_big := by
      dsimp [latticePairing]
      decide
    hhodge_index := by
      intro v hv_ne horth
      have hv1_zero : v 1 = 0 := by
        have heq : latticePairing !![(-2 : ℤ), 1; 1, 0] (![1, 2]) v = v 1 := by
          norm_num [latticePairing, Fin.sum_univ_two]
        omega
      have hv0_ne : v 0 ≠ 0 := by
        intro hv0
        apply hv_ne
        funext i
        fin_cases i
        · exact hv0
        · exact hv1_zero
      have hsq : 0 < (v 0) * (v 0) := mul_self_pos.mpr hv0_ne
      have heval : latticePairing !![(-2 : ℤ), 1; 1, 0] v v = -2 * ((v 0) * (v 0)) := by
        norm_num [latticePairing, Fin.sum_univ_two, hv1_zero]
        ring
      rw [heval]
      omega
    k := 1
    hk_pos := by decide
    adeRoots := fun _ => ![1, 0]
    hade_self_neg_two := by
      intro a; fin_cases a; dsimp [latticePairing]; decide
    hade_offdiag_nonneg := by
      intro a b hab; fin_cases a; fin_cases b; exact (hab rfl).elim
    hH_contracts_ade := by
      intro a; fin_cases a; dsimp [latticePairing]; decide
    hade_neg_def := by
      intro c hc
      have hc0 : c 0 ≠ 0 := by
        intro h0
        apply hc
        funext i; fin_cases i; exact h0
      have hsq : 0 < (c 0) * (c 0) := mul_self_pos.mpr hc0
      have heval :
          latticePairing
            (Matrix.of fun a b : Fin 1 =>
              latticePairing !![(-2 : ℤ), 1; 1, 0] (![1, 0]) (![1, 0])) c c =
          -2 * ((c 0) * (c 0)) := by
        simp only [latticePairing, Fin.sum_univ_one, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [heval]
      omega
  }
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨![1, 0], hp10⟩,
      kobayashiDiscPseudodist_self puncturedC2,
      kobayashiDiscPseudodist_nonneg puncturedC2, ?_⟩
    intro p hp
    have hp_ne : p ≠ 0 := hp
    let g : ℂ → (Fin 2 → ℂ) := fun z => Complex.exp z • p
    have hg_diff : Differentiable ℂ g :=
      differentiable_pi.mpr (fun i => Complex.differentiable_exp.mul (differentiable_const (p i)))
    have hg_mem : ∀ z : ℂ, g z ∈ puncturedC2 := by
      intro z hz
      have hp0 : p = (Complex.exp z)⁻¹ • (Complex.exp z • p) := by
        rw [inv_smul_smul₀ (Complex.exp_ne_zero z)]
      dsimp [g] at hz
      rw [hz, smul_zero] at hp0
      exact hp_ne hp0
    let q : Fin 2 → ℂ := g 1
    have hp_ne_q : p ≠ q := by
      intro heq
      have hsub : ((1 : ℂ) - Complex.exp 1) • p = 0 := by
        rw [sub_smul, one_smul]
        exact sub_eq_zero.mpr heq
      have hcoeff_ne : (1 : ℂ) - Complex.exp 1 ≠ 0 := sub_ne_zero.mpr hexp1_ne_one.symm
      have hp0 : p = ((1 : ℂ) - Complex.exp 1)⁻¹ • (((1 : ℂ) - Complex.exp 1) • p) := by
        rw [inv_smul_smul₀ hcoeff_ne]
      rw [hsub, smul_zero] at hp0
      exact hp_ne hp0
    have hdist0 : kobayashiDiscPseudodist puncturedC2 p q = 0 := by
      have hg0 : g 0 = p := by simp [g]
      simpa only [hg0] using kobayashiDiscPseudodist_eq_zero_of_entireCurve g hg_diff hg_mem 1
    exact ⟨q, hp, hg_mem 1, hp_ne_q, hdist0⟩
  · let gLine : ℂ → (Fin 2 → ℂ) := fun z => ![1, z]
    have hg_diff : Differentiable ℂ gLine := by
      rw [differentiable_pi]
      intro i
      fin_cases i
      · simp [gLine]
      · simp [gLine]
    have hg_mem : ∀ z : ℂ, gLine z ∈ puncturedC2 := by
      intro z hz
      have hv := congrFun hz 0
      simp [gLine] at hv
    refine not_archiveHyperbolicModulo_of_nonradial_entireCurve gLine hg_diff hg_mem 1 ?_
      (Or.inl (Set.notMem_empty _))
    intro c hc
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc 1
    simp [gLine] at hc0 hc1
  · refine ⟨{
      hN_ge_two := le_rfl
      lattice := hk3_lat
      U := puncturedC2
      hU_nonempty := ⟨![1, 0], hp10⟩
      hlocal_holo_curve := by
        intro x hx
        have hx_ne : x ≠ 0 := hx
        let γ : ℂ → (Fin 2 → ℂ) := fun z => Complex.exp z • x
        have hγ_diff : Differentiable ℂ γ :=
          differentiable_pi.mpr (fun i => Complex.differentiable_exp.mul (differentiable_const (x i)))
        have hγ_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, γ z ∈ puncturedC2 := by
          intro z _ hz
          have hx0 : x = (Complex.exp z)⁻¹ • (Complex.exp z • x) := by
            rw [inv_smul_smul₀ (Complex.exp_ne_zero z)]
          dsimp [γ] at hz
          rw [hz, smul_zero] at hx0
          exact hx_ne hx0
        refine ⟨γ, hγ_diff.differentiableOn, hγ_mem, by simp [γ], (1 / 2 : ℂ), ?_, ?_⟩
        · norm_num [Metric.mem_ball]
        · intro heq
          have hexp_half_ne : Complex.exp (1 / 2 : ℂ) ≠ 1 := by
            intro h1
            have hof : ((Real.exp (1 / 2) : ℝ) : ℂ) = Complex.exp (1 / 2 : ℂ) := by
              simp [Complex.ofReal_exp]
            have hre : Real.exp (1 / 2) = 1 := Complex.ofReal_injective (hof.trans h1)
            have hgt : (1 : ℝ) < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
            linarith
          have hsub : (Complex.exp (1 / 2 : ℂ) - 1) • x = 0 := by
            rw [sub_smul, one_smul]
            exact sub_eq_zero.mpr heq
          have hcoeff_ne : Complex.exp (1 / 2 : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hexp_half_ne
          have hx0 : x = (Complex.exp (1 / 2 : ℂ) - 1)⁻¹ • ((Complex.exp (1 / 2 : ℂ) - 1) • x) := by
            rw [inv_smul_smul₀ hcoeff_ne]
          rw [hsub, smul_zero] at hx0
          exact hx_ne hx0
    }⟩
  · refine ⟨⟨![1, 0, 0, 0], ?_⟩, ?_⟩
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h; have hv := congrFun h 0; simp at hv
    · intro x hx y hy z hz
      have hK : Finset.univ \ (Finset.univ.erase (0 : Fin 4 → ZMod 2)) = {0} := by
        ext v; simp
      rw [hK, Finset.mem_singleton] at hx hy hz ⊢
      rw [hx, hy, hz]
      simp

/-- Standard checklist aliases (`tools/spec_integrity_checklist.md` Rule 3). -/
theorem exists_nontrivial_satisfier :
    IntrinsicSmoothLocusZeroDist puncturedC2 ∧
    ¬ BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo puncturedC2 ∅ ∧
    Nonempty (NonAffineK3ADEComplexModel 2) ∧
    IsKummerGoodOrbifoldDeletion (Finset.univ.erase 0) :=
  stub_satisfier_check

theorem exists_counterexample_without_key_hyp :
    (∀ {X : Type} (U : Set X) (d : X → X → ℝ) (x y : X),
      y ∉ U → d x y = 0 → ¬ SmoothLocusZeroDistPair U d x y) ∧
    ¬ SmoothLocusZeroDist ({true} : Set Bool) (fun _ _ => 0) ∧
    (∀ (d : Bool → Bool → ℝ), ¬ SmoothLocusZeroDist (∅ : Set Bool) d) ∧
    ¬ IntrinsicSmoothLocusZeroDist ({![0, 0], ![1, 0]} : Set (Fin 2 → ℂ)) ∧
    (¬ ∃ L : NonAffineK3ADELatticeSpec, MatchesAstraBadSignature L) ∧
    IsKummerBadOrbifoldDeletion ({0} : Finset (Fin 4 → ZMod 2)) :=
  stub_falsifier_check

end GateA_W5_08_v2
