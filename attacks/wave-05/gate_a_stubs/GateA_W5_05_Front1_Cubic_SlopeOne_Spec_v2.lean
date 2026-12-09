import Mathlib
import AbcInequalityRelative
import EffectiveMordellSharp
import EffectiveRoth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Gate-A Hardened Specification v2: `W5-05` (Front 1 Multi-Scale Cubic & Slope-One Beyond Tame Conservation)

Author: Carbon (Gemini 4 Carbon) — Gate-A v2 Hardening after Astra `6.2 max` Red-Team Audit (`df16c9d`)
Protocol: 4-Layer Specification Integrity Protocol (`tools/spec_integrity_checklist.md`)

Directly imports unmodified:
- `AbcInequalityRelative`
- `EffectiveMordellSharp`
- `EffectiveRoth`

## Hardened Closures Against Astra `6.2 max` v1 Red-Team Exploits
1. **Closes `ProbeSingle.fake_rational_map` (`den = 0`):** `IsSingleRationalOrbitPullback` now requires
   `1 ≤ m` and `∀ i, den i ≠ 0` (`rejects_astra_zero_denom_rational_map`).
2. **Closes `CubicCheat` & `ProbeRothReuse` (`t ↦ (t, t + 1)` single-orbit repackaging & `A_lead = |γ - p/q|⁻¹`):**
   - `Target_W5_05_PlasticCubicBreakthrough` and `Target_W5_05_PureCubicBreakthrough` directly assert the
     all-`q > 0` irrationality inequality `∃ c > 0, ∀ (p : ℤ) (q : ℕ), 0 < q → c / (q : ℝ) ^ μ < |γ - (p : ℝ) / q|`
     with `2 ≤ μ < bugeaudGyoryPlasticBaselineExp` (`3 - 1 / (2^26 * 3^54)`) or `2 ≤ μ < voutierPureBaselineExp`
     (`24321 / 10000`), paired with a genuine `MultiOrbitCubicSystem`.
   - `MultiOrbitCubicDatum` requires an actual irreducible cubic root `(f, γ)`, forbids divisibility over `ℚ`
     by ANY affine linear difference `X_i - X_j - c` (`¬ IsDivisibleByLinearDiff P`), enforces genuine
     partial degrees `P.degreeOf i = r i ≥ 1` and non-constant primary specialization in `X₀`, requires
     all evaluation coordinates to lie in the close neighborhood `|p_i/q_i - γ| ≤ 1 / 4` (geometrically
     eliminating `t ↦ (t, t + 1)`), requires an actual nonzero integer cleared-evaluation witness
     `(N_int : ℝ) = (denomScale : ℝ) * P(pVec/qVec)` (`denomScale : ℕ`), removes the uncoupled `A_lead`,
     `R_rem`, `denomExp`, and `archGainExp` loophole fields completely, and enforces the honest weighted
     degree-to-contact sum `∑ i, (r i : ℝ) / (hVec i : ℝ) < 3` directly from `(r, hVec)`!
   - Layer-2 satisfier runs at an **actual irreducible cubic root `γ = ∛2`** of `pureCubicPoly` using
     Thue's Padé polynomial `2 X₁³ - 3 X₀ X₁² + 2` (NOT at `γ = 0` and NOT on `X₀ - X₁`).
3. **Closes `ProbeGap.projection` & `ProbeGap.negative_slope_fractional_degree`:**
   - `NumberFieldCoverSavingMechanism` contains **ZERO** target `AllFieldsAt` field, enforces the genuine
     height-lifting inequality `absoluteLogHeight x ≤ [K : F] * absoluteLogHeight y`, and derives
     `AllFieldsAt (1 + 1 / (t + 1))` from a source `AllFieldsAt A₀ B₀ C₀ E₀` via the compiled kernel theorem
     `coverSavingMechanism_sound`.
   - `CoverSavingEnvelopeDatum` uses integer cover degree `m : ℕ` (`2 ≤ m`), positive base AND lifted
     radicals (`0 < radF`, `0 < radK`), and nonnegative discriminant slopes (`0 ≤ B_src`, `0 ≤ B_tgt`).
   - `Target_W5_05_CoverConservationAndSlopeGap` explicitly includes `ZeroCoverSiegelFixedSlopeAbc` (`B89`).

Zero `sorry`, zero `admit`, zero custom `axiom`, zero reference to `*.statement`.
-/

noncomputable section

namespace GateA_W5_05_v2

/-! ## Part A. Multi-Orbit / Non-Rational-Pullback Cubic Evaluation System -/

/-- Benchmark pure cubic polynomial `X^3 - 2` (`√[3]{2}`). -/
def pureCubicPoly : Polynomial ℤ :=
  Polynomial.X ^ 3 - 2

/-- Benchmark plastic cubic polynomial `X^3 - X - 1` (`β^3 - β - 1 = 0`). -/
def plasticCubicPoly : Polynomial ℤ :=
  Polynomial.X ^ 3 - Polynomial.X - 1

/-- Voutier (2007) Theorem 2.1 unconditional irrationality exponent baseline `2.4321` for `√[3]{2}` (`B87`). -/
def voutierPureBaselineExp : ℝ :=
  24321 / 10000

/-- Bugeaud–Győry (1996) Theorem 3 explicit constant `C = 2^26 * 3^54` for `β^3 - β - 1 = 0` (`B87`). -/
def bugeaudGyoryPlasticC : ℕ :=
  2 ^ 26 * 3 ^ 54

/-- Bugeaud–Győry (1996) unconditional irrationality exponent baseline `3 - 1 / (2^26 * 3^54)` (`B87`). -/
def bugeaudGyoryPlasticBaselineExp : ℝ :=
  3 - 1 / (bugeaudGyoryPlasticC : ℝ)

/-- Specification that `(f, γ)` is an irreducible cubic over `ℤ` with real root `γ`. -/
def IsIrreducibleCubicRoot (f : Polynomial ℤ) (γ : ℝ) : Prop :=
  f.natDegree = 3 ∧
  Irreducible (f.map (Int.castRingHom ℚ)) ∧
  Polynomial.aeval γ f = 0

/-- Direct all-`q > 0` effective irrationality measure strictly below baseline `μ₀`:
`0 < c`, `2 ≤ μ < μ₀`, and `c / q^μ < |γ - p / q|` for ALL `p : ℤ` and `0 < q`. -/
structure EffectiveIrrationalityMeasure (γ μ₀ : ℝ) where
  μ : ℝ
  c : ℝ
  hc_pos : 0 < c
  hμ_ge_two : 2 ≤ μ
  hμ_lt_base : μ < μ₀
  hmeasure : ∀ (p : ℤ) (q : ℕ), 0 < q →
    c / (q : ℝ) ^ μ < |γ - (p : ℝ) / (q : ℝ)|

/-- Cleared univariate polynomial produced by pulling back `P : MvPolynomial (Fin m) ℤ`
of multidegree `≤ r` along a single rational curve `T ↦ (numᵢ(T) / denᵢ(T))`. -/
def clearedRationalOrbit {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (r : Fin m → ℕ)
    (num den : Fin m → Polynomial ℚ) : Polynomial ℚ :=
  ∑ a ∈ P.support,
    Polynomial.C (P.coeff a : ℚ) *
      ∏ i : Fin m, (num i) ^ (a i) * (den i) ^ (r i - a i)

/-- Hardened single-rational-orbit pullback predicate (`B85`):
explicitly requires `1 ≤ m` and NONZERO denominators `∀ i, den i ≠ 0`
(closing Astra's `ProbeSingle.fake_rational_map` `den = 0` exploit). -/
def IsSingleRationalOrbitPullback {m : ℕ}
    (f : Polynomial ℤ) (P : MvPolynomial (Fin m) ℤ) (r d : Fin m → ℕ)
    (h : ℕ) (num den : Fin m → Polynomial ℚ) : Prop :=
  1 ≤ m ∧
  (∀ i, den i ≠ 0) ∧
  (∀ a ∈ P.support, ∀ i, a i ≤ r i) ∧
  (∀ i, (num i).natDegree ≤ d i ∧ (den i).natDegree ≤ d i) ∧
  clearedRationalOrbit P r num den ≠ 0 ∧
  (f.map (Int.castRingHom ℚ)) ^ h ∣ clearedRationalOrbit P r num den

/-- Predicate detecting whether `P : MvPolynomial (Fin m) ℤ` is divisible over `ℚ` by any
affine/linear difference `X_i - X_j - c` (`i ≠ j`, `c : ℚ`), such as `X₀ - X₁` (`t ↦ (t, t)`)
or `X₀ - X₁ + 1` (`t ↦ (t, t + 1)`). -/
def IsDivisibleByLinearDiff {m : ℕ} (P : MvPolynomial (Fin m) ℤ) : Prop :=
  ∃ (i j : Fin m) (c : ℚ), i ≠ j ∧
    (MvPolynomial.X i - MvPolynomial.X j - MvPolynomial.C c : MvPolynomial (Fin m) ℚ) ∣
      MvPolynomial.map (Int.castRingHom ℚ) P

/-- Univariate specialization `X₀ ↦ P(X₀, p₁/q₁, ..., p_{m-1}/q_{m-1}) ∈ ℚ[X]` in the primary
coordinate `0 : Fin m`, fixing all auxiliary coordinates `i ≠ 0` to `pVec i / qVec i`. -/
def primaryUnivariateSpecialization {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (pVec : Fin m → ℤ) (qVec : Fin m → ℕ) : Polynomial ℚ :=
  MvPolynomial.aeval
    (fun i : Fin m =>
      if i.1 = 0 then (Polynomial.X : Polynomial ℚ)
      else Polynomial.C ((pVec i : ℚ) / (qVec i : ℚ)))
    P

/-- Hardened `m`-variable Multi-Orbit Cubic Evaluation Datum at an irreducible cubic root `(f, γ)`:
- Requires `hcubic : IsIrreducibleCubicRoot f γ` (`γ` cannot be a rational dummy `0`).
- Forbids divisibility by ANY linear difference `X_i - X_j - c` (`hnot_linear_diff`).
- Enforces exact positive partial degree `P.degreeOf i = r i ≥ 1` in every variable, honest weighted
  Taylor contact orders `hVec i ≥ 1` at `(γ, ..., γ)` on `|u_i - γ| ≤ 1`, and genuine cubic-beating
  degree-to-contact sum `∑ i, (r i : ℝ) / (hVec i : ℝ) < 3` (no dummy `denomExp`/`archGainExp`).
- Requires ALL rational coordinates `p_i / q_i` to be pairwise distinct from `p_0 / q_0` (for `i ≠ 0`),
  lie within `1 / 4` of `γ` (`|p_i / q_i - γ| ≤ 1 / 4`, ruling out `t ↦ (t, t + 1)`), keep the
  primary specialization non-constant in `X₀` (`1 ≤ (primaryUnivariateSpecialization P pVec qVec).natDegree`),
  clear to an actual nonzero integer `N_int : ℤ` under `denomScale : ℕ` (`denomScale ≤ ∏ i, q_i^(r_i)`),
  and control the auxiliary-coordinate Taylor tail directly via `C_arch` (zero free `A_lead`/`R_rem`). -/
structure MultiOrbitCubicDatum (m : ℕ) (f : Polynomial ℤ) (γ : ℝ) where
  hcubic : IsIrreducibleCubicRoot f γ
  hm_ge_two : 2 ≤ m
  P : MvPolynomial (Fin m) ℤ
  hP_ne_zero : P ≠ 0
  hnot_linear_diff : ¬ IsDivisibleByLinearDiff P
  r : Fin m → ℕ
  hr_pos : ∀ i, 1 ≤ r i
  hdeg_exact : ∀ i, P.degreeOf i = r i
  hdeg_le : ∀ a ∈ P.support, ∀ i, a i ≤ r i
  hVec : Fin m → ℕ
  hh_pos : ∀ i, 1 ≤ hVec i
  hdiag_zero : MvPolynomial.aeval (fun _ : Fin m => γ) P = 0
  hratio_sum_lt_three : (∑ i : Fin m, (r i : ℝ) / (hVec i : ℝ)) < 3
  coeffL1Budget : ℝ
  hcoeff_budget : (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ coeffL1Budget
  C_arch : ℝ
  hC_arch_pos : 0 < C_arch
  harch_contact : ∀ u : Fin m → ℝ, (∀ i, |u i - γ| ≤ 1) →
    |MvPolynomial.aeval u P| ≤ C_arch * ∑ i : Fin m, |u i - γ| ^ (hVec i)
  pVec : Fin m → ℤ
  qVec : Fin m → ℕ
  hq_pos : ∀ i, 1 ≤ qVec i
  hcoords_near : ∀ i : Fin m, |(pVec i : ℝ) / (qVec i : ℝ) - γ| ≤ 1 / 4
  hdistinct_from_primary : ∀ i : Fin m, i.1 ≠ 0 →
    (pVec ⟨0, by omega⟩ : ℚ) / (qVec ⟨0, by omega⟩ : ℚ) ≠ (pVec i : ℚ) / (qVec i : ℚ)
  hprimary_nonconst : 1 ≤ (primaryUnivariateSpecialization P pVec qVec).natDegree
  heval_ne_zero : MvPolynomial.aeval (fun i => (pVec i : ℚ) / (qVec i : ℚ)) P ≠ 0
  denomScale : ℕ
  hdenom_pos : 1 ≤ denomScale
  hdenom_le_prod : denomScale ≤ ∏ i : Fin m, (qVec i) ^ (r i)
  hinteg_witness : ∃ N_int : ℤ, N_int ≠ 0 ∧
    (N_int : ℝ) = (denomScale : ℝ) *
      MvPolynomial.aeval (fun i => (pVec i : ℝ) / (qVec i : ℝ)) P
  haux_tail_small :
    (denomScale : ℝ) * C_arch *
      (∑ i ∈ Finset.univ.erase ⟨0, by omega⟩,
        |(pVec i : ℝ) / (qVec i : ℝ) - γ| ^ (hVec i)) < 1 / 2

/-- Hardened Multi-Orbit Cubic Evaluation System for `(f, γ, μ₀)`:
assigns a genuine `MultiOrbitCubicDatum m f γ` anchored at `(p, q)` (`pVec 0 = p`, `qVec 0 = q`)
to every close rational approximant `|γ - p/q| ≤ 1 / 4` (`q ≥ q₀`), directly forcing an all-`q > 0`
`EffectiveIrrationalityMeasure γ μ₀` via `multiOrbitCubicSystem_sound`. -/
structure MultiOrbitCubicSystem (f : Polynomial ℤ) (γ μ₀ : ℝ) where
  hcubic : IsIrreducibleCubicRoot f γ
  q₀ : ℕ
  hq₀_pos : 1 ≤ q₀
  μ : ℝ
  c : ℝ
  hc_pos : 0 < c
  hc_le_quarter : c ≤ 1 / 4
  hμ_ge_two : 2 ≤ μ
  hμ_lt_base : μ < μ₀
  datumAt : ∀ (p : ℤ) (q : ℕ), q₀ ≤ q → |γ - (p : ℝ) / (q : ℝ)| ≤ 1 / 4 →
    Σ m : ℕ,
      { D : MultiOrbitCubicDatum m f γ //
        D.pVec ⟨0, by have := D.hm_ge_two; omega⟩ = p ∧
        D.qVec ⟨0, by have := D.hm_ge_two; omega⟩ = q ∧
        2 * (D.denomScale : ℝ) * D.C_arch *
          (c / (q : ℝ) ^ μ) ^ (D.hVec ⟨0, by have := D.hm_ge_two; omega⟩) ≤ 1 }

/-- Helper lemma: no real root `γ` of an irreducible cubic `f : Polynomial ℤ` can be rational. -/
theorem cubic_root_ne_rat {f : Polynomial ℤ} {γ : ℝ}
    (hf : IsIrreducibleCubicRoot f γ) (r : ℚ) : γ ≠ (r : ℝ) := by
  intro hγ
  rcases hf with ⟨hdeg, hirr, hroot⟩
  let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hfQ_deg : fQ.natDegree = 3 := by
    dsimp [fQ]
    rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have heval_real : ((Polynomial.eval r fQ : ℚ) : ℝ) = 0 := by
    have hhom := Polynomial.hom_eval₂ f (Int.castRingHom ℚ) (Rat.castHom ℝ) r
    have hcomp_hom : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
      ext n
      simp
    rw [hcomp_hom] at hhom
    have hr_root : Polynomial.eval₂ (Int.castRingHom ℝ) (r : ℝ) f = 0 := by
      simpa [Polynomial.aeval_def, hγ] using hroot
    have heq : Polynomial.eval r fQ = Polynomial.eval₂ (Int.castRingHom ℚ) r f := by
      dsimp [fQ]
      rw [Polynomial.eval_map]
    rw [heq]
    simpa using hhom.trans hr_root
  have heval_rat : Polynomial.eval r fQ = 0 := by exact_mod_cast heval_real
  have hdvd : (Polynomial.X - Polynomial.C r) ∣ fQ :=
    Polynomial.dvd_iff_isRoot.mpr heval_rat
  rcases hdvd with ⟨g, hg⟩
  have hlin_deg : (Polynomial.X - Polynomial.C r).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C r
  have hlin_ne : (Polynomial.X - Polynomial.C r) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero r
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, mul_zero] at hg
    rw [hg, Polynomial.natDegree_zero] at hfQ_deg
    omega
  have hg_deg : g.natDegree = 2 := by
    have hmul := Polynomial.natDegree_mul hlin_ne hg_ne
    rw [← hg, hfQ_deg, hlin_deg] at hmul
    omega
  rcases hirr.isUnit_or_isUnit hg with hu1 | hu2
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu1
    omega
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu2
    omega

/-- Soundness Theorem (Large `q ≥ q₀`): every hardened `MultiOrbitCubicSystem` forces
`S.c / q^S.μ < |γ - p / q|` for all `q ≥ S.q₀` using ONLY `C_arch` and `hinteg_witness`. -/
theorem multiOrbitCubicSystem_sound_ge_q0 {f : Polynomial ℤ} {γ μ₀ : ℝ}
    (S : MultiOrbitCubicSystem f γ μ₀) :
    ∀ (p : ℤ) (q : ℕ), S.q₀ ≤ q →
      S.c / (q : ℝ) ^ S.μ < |γ - (p : ℝ) / (q : ℝ)| := by
  intro p q hq
  have hq_pos_nat : 1 ≤ q := le_trans S.hq₀_pos hq
  have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos_nat
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by norm_num) hq_ge_one
  have hrpow_ge_one : (1 : ℝ) ≤ (q : ℝ) ^ S.μ :=
    Real.one_le_rpow hq_ge_one (by linarith [S.hμ_ge_two])
  have hrpow_pos : (0 : ℝ) < (q : ℝ) ^ S.μ := lt_of_lt_of_le (by norm_num) hrpow_ge_one
  have htarget_pos : 0 < S.c / (q : ℝ) ^ S.μ := div_pos S.hc_pos hrpow_pos
  have htarget_le_quarter : S.c / (q : ℝ) ^ S.μ ≤ 1 / 4 := by
    calc
      S.c / (q : ℝ) ^ S.μ ≤ S.c / 1 :=
        div_le_div_of_nonneg_left (le_of_lt S.hc_pos) (by norm_num) hrpow_ge_one
      _ = S.c := div_one S.c
      _ ≤ 1 / 4 := S.hc_le_quarter
  by_cases hclose : |γ - (p : ℝ) / (q : ℝ)| ≤ 1 / 4
  · obtain ⟨m, ⟨D, hp0, hq0, hbudget⟩⟩ := S.datumAt p q hq hclose
    let i0 : Fin m := ⟨0, by have := D.hm_ge_two; omega⟩
    obtain ⟨N_int, hN_ne, hN_eq⟩ := D.hinteg_witness
    have hN_ge_one : (1 : ℝ) ≤ |(N_int : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |N_int| := Int.one_le_abs hN_ne
      exact_mod_cast h1
    have hd_ge_one : (1 : ℝ) ≤ (D.denomScale : ℝ) := by exact_mod_cast D.hdenom_pos
    have hlower :
        (1 : ℝ) ≤ (D.denomScale : ℝ) *
          |MvPolynomial.aeval (fun i => (D.pVec i : ℝ) / (D.qVec i : ℝ)) D.P| := by
      calc
        (1 : ℝ) ≤ |(N_int : ℝ)| := hN_ge_one
        _ = |(D.denomScale : ℝ) *
              MvPolynomial.aeval (fun i => (D.pVec i : ℝ) / (D.qVec i : ℝ)) D.P| := by
              rw [hN_eq]
        _ = (D.denomScale : ℝ) *
              |MvPolynomial.aeval (fun i => (D.pVec i : ℝ) / (D.qVec i : ℝ)) D.P| := by
              rw [abs_mul, abs_of_nonneg (by linarith)]
    have hu_le_one : ∀ i : Fin m, |(D.pVec i : ℝ) / (D.qVec i : ℝ) - γ| ≤ 1 := by
      intro i
      linarith [D.hcoords_near i]
    have hcontact := D.harch_contact (fun i => (D.pVec i : ℝ) / (D.qVec i : ℝ)) hu_le_one
    have hsplit :
        (∑ i : Fin m, |(D.pVec i : ℝ) / (D.qVec i : ℝ) - γ| ^ (D.hVec i)) =
          |(D.pVec i0 : ℝ) / (D.qVec i0 : ℝ) - γ| ^ (D.hVec i0) +
          ∑ i ∈ Finset.univ.erase i0, |(D.pVec i : ℝ) / (D.qVec i : ℝ) - γ| ^ (D.hVec i) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hp0' : D.pVec i0 = p := hp0
    have hq0' : D.qVec i0 = q := hq0
    have hprim_abs :
        |(D.pVec i0 : ℝ) / (D.qVec i0 : ℝ) - γ| = |γ - (p : ℝ) / (q : ℝ)| := by
      rw [hp0', hq0', abs_sub_comm]
    have hscaled :
        (1 : ℝ) ≤ (D.denomScale : ℝ) * D.C_arch * |γ - (p : ℝ) / (q : ℝ)| ^ (D.hVec i0) +
          (D.denomScale : ℝ) * D.C_arch *
            (∑ i ∈ Finset.univ.erase i0,
              |(D.pVec i : ℝ) / (D.qVec i : ℝ) - γ| ^ (D.hVec i)) := by
      calc
        (1 : ℝ) ≤ (D.denomScale : ℝ) *
            |MvPolynomial.aeval (fun i => (D.pVec i : ℝ) / (D.qVec i : ℝ)) D.P| := hlower
        _ ≤ (D.denomScale : ℝ) *
            (D.C_arch * ∑ i : Fin m, |(D.pVec i : ℝ) / (D.qVec i : ℝ) - γ| ^ (D.hVec i)) :=
            mul_le_mul_of_nonneg_left hcontact (by linarith)
        _ = (D.denomScale : ℝ) * D.C_arch * |γ - (p : ℝ) / (q : ℝ)| ^ (D.hVec i0) +
            (D.denomScale : ℝ) * D.C_arch *
              (∑ i ∈ Finset.univ.erase i0,
                |(D.pVec i : ℝ) / (D.qVec i : ℝ) - γ| ^ (D.hVec i)) := by
            rw [hsplit, hprim_abs]
            ring
    have htail : (D.denomScale : ℝ) * D.C_arch *
        (∑ i ∈ Finset.univ.erase i0,
          |(D.pVec i : ℝ) / (D.qVec i : ℝ) - γ| ^ (D.hVec i)) < 1 / 2 := D.haux_tail_small
    have hhalf_lt :
        (1 / 2 : ℝ) < (D.denomScale : ℝ) * D.C_arch * |γ - (p : ℝ) / (q : ℝ)| ^ (D.hVec i0) := by
      linarith
    have hDC_pos : 0 < 2 * (D.denomScale : ℝ) * D.C_arch :=
      mul_pos (mul_pos (by norm_num) (by linarith)) D.hC_arch_pos
    by_contra hnot
    have hle : |γ - (p : ℝ) / (q : ℝ)| ≤ S.c / (q : ℝ) ^ S.μ := le_of_not_gt hnot
    have hpow_le :
        |γ - (p : ℝ) / (q : ℝ)| ^ (D.hVec i0) ≤ (S.c / (q : ℝ) ^ S.μ) ^ (D.hVec i0) :=
      pow_le_pow_left₀ (abs_nonneg _) hle (D.hVec i0)
    have hmul :
        2 * (D.denomScale : ℝ) * D.C_arch * |γ - (p : ℝ) / (q : ℝ)| ^ (D.hVec i0) ≤ 1 := by
      calc
        2 * (D.denomScale : ℝ) * D.C_arch * |γ - (p : ℝ) / (q : ℝ)| ^ (D.hVec i0)
          ≤ 2 * (D.denomScale : ℝ) * D.C_arch * (S.c / (q : ℝ) ^ S.μ) ^ (D.hVec i0) :=
            mul_le_mul_of_nonneg_left hpow_le (le_of_lt hDC_pos)
        _ ≤ 1 := hbudget
    linarith
  · exact lt_of_le_of_lt htarget_le_quarter (lt_of_not_ge hclose)

/-- All-`q > 0` Soundness Theorem: every `MultiOrbitCubicSystem` automatically yields a full all-`q > 0`
`EffectiveIrrationalityMeasure γ μ₀` (`∃ c > 0, ∀ p : ℤ, ∀ q : ℕ, 0 < q → c / q^S.μ < |γ - p / q|`). -/
theorem multiOrbitCubicSystem_sound {f : Polynomial ℤ} {γ μ₀ : ℝ}
    (S : MultiOrbitCubicSystem f γ μ₀) :
    (∃ c > 0, ∀ (p : ℤ) (q : ℕ), 0 < q →
      c / (q : ℝ) ^ S.μ < |γ - (p : ℝ) / (q : ℝ)|) ∧
    Nonempty (EffectiveIrrationalityMeasure γ μ₀) := by
  have hsingle_q : ∀ q : ℕ, 0 < q →
      ∃ c_q > 0, ∀ p : ℤ, c_q / (q : ℝ) ^ S.μ < |γ - (p : ℝ) / (q : ℝ)| := by
    intro q hq
    have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hrpow_pos : (0 : ℝ) < (q : ℝ) ^ S.μ :=
      Real.rpow_pos_of_pos hq_real S.μ
    let m : ℤ := Int.floor ((q : ℝ) * γ)
    have hne0 : γ ≠ ((m : ℚ) / (q : ℚ) : ℝ) := by
      simpa using cubic_root_ne_rat S.hcubic ((m : ℚ) / (q : ℚ))
    have hne1 : γ ≠ (((m + 1 : ℤ) : ℚ) / (q : ℚ) : ℝ) := by
      simpa using cubic_root_ne_rat S.hcubic (((m + 1 : ℤ) : ℚ) / (q : ℚ))
    have hd0 : 0 < |γ - (m : ℝ) / (q : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (by simpa using hne0))
    have hd1 : 0 < |γ - ((m + 1 : ℤ) : ℝ) / (q : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (by simpa using hne1))
    have hd2 : 0 < 1 / (q : ℝ) := div_pos (by norm_num) hq_real
    let δ : ℝ :=
      min |γ - (m : ℝ) / (q : ℝ)|
        (min |γ - ((m + 1 : ℤ) : ℝ) / (q : ℝ)| (1 / (q : ℝ)))
    have hδ_pos : 0 < δ := lt_min hd0 (lt_min hd1 hd2)
    refine ⟨(δ / 2) * (q : ℝ) ^ S.μ, mul_pos (half_pos hδ_pos) hrpow_pos, ?_⟩
    intro p
    have hdiv : ((δ / 2) * (q : ℝ) ^ S.μ) / (q : ℝ) ^ S.μ = δ / 2 :=
      mul_div_cancel_right₀ (δ / 2) (ne_of_gt hrpow_pos)
    rw [hdiv]
    have hlt : δ / 2 < δ := half_lt_self hδ_pos
    apply lt_of_lt_of_le hlt
    by_cases hp_eq0 : p = m
    · subst hp_eq0
      exact min_le_left _ _
    · by_cases hp_eq1 : p = m + 1
      · subst hp_eq1
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      · apply le_trans (min_le_right _ _)
        apply le_trans (min_le_right _ _)
        have hfloor_le : (m : ℝ) ≤ (q : ℝ) * γ := Int.floor_le ((q : ℝ) * γ)
        have hlt_floor : (q : ℝ) * γ < (m : ℝ) + 1 := Int.lt_floor_add_one ((q : ℝ) * γ)
        by_cases hle_m : p ≤ m
        · have hp_le : p ≤ m - 1 := by omega
          have hp_real : (p : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast hp_le
          have hdiff : 1 ≤ (q : ℝ) * γ - (p : ℝ) := by linarith
          have hquot : 1 / (q : ℝ) ≤ γ - (p : ℝ) / (q : ℝ) := by
            rw [le_sub_iff_add_le, ← add_div]
            exact (div_le_iff₀ hq_real).mpr (by linarith)
          exact le_trans hquot (le_abs_self _)
        · have hp_ge : m + 2 ≤ p := by omega
          have hp_real : (m : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hp_ge
          have hdiff : 1 ≤ (p : ℝ) - (q : ℝ) * γ := by linarith
          have hquot : 1 / (q : ℝ) ≤ (p : ℝ) / (q : ℝ) - γ := by
            rw [le_sub_iff_add_le]
            have hmul : (1 / (q : ℝ) + γ) * (q : ℝ) = 1 + (q : ℝ) * γ := by
              field_simp [ne_of_gt hq_real]
            have h1 : (1 / (q : ℝ) + γ) * (q : ℝ) ≤ (p : ℝ) := by linarith
            exact (le_div_iff₀ hq_real).mpr h1
          have habs : (p : ℝ) / (q : ℝ) - γ ≤ |γ - (p : ℝ) / (q : ℝ)| := by
            rw [abs_sub_comm]
            exact le_abs_self _
          exact le_trans hquot habs
  have hfin : ∀ B : ℕ, ∃ c > 0, c ≤ S.c ∧
      ∀ (q : ℕ), 0 < q → q < B → ∀ p : ℤ,
        c / (q : ℝ) ^ S.μ < |γ - (p : ℝ) / (q : ℝ)| := by
    intro B
    induction B with
    | zero =>
      refine ⟨S.c, S.hc_pos, le_rfl, ?_⟩
      intro q _ hq0
      omega
    | succ B ih =>
      rcases ih with ⟨cB, hcB_pos, hcB_le, hcB⟩
      by_cases hB0 : B = 0
      · subst hB0
        refine ⟨cB, hcB_pos, hcB_le, ?_⟩
        intro q hq_pos hq_lt
        omega
      · have hB_pos : 0 < B := Nat.pos_of_ne_zero hB0
        rcases hsingle_q B hB_pos with ⟨c_cur, hcur_pos, hcur⟩
        refine ⟨min cB c_cur, lt_min hcB_pos hcur_pos, le_trans (min_le_left _ _) hcB_le, ?_⟩
        intro q hq_pos hq_lt p
        have hrpow_pos : (0 : ℝ) < (q : ℝ) ^ S.μ :=
          Real.rpow_pos_of_pos (by exact_mod_cast hq_pos) S.μ
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq_lt with hlt | rfl
        · exact lt_of_le_of_lt
            (div_le_div_of_nonneg_right (min_le_left _ _) (le_of_lt hrpow_pos))
            (hcB q hq_pos hlt p)
        · exact lt_of_le_of_lt
            (div_le_div_of_nonneg_right (min_le_right _ _) (le_of_lt hrpow_pos))
            (hcur p)
  rcases hfin S.q₀ with ⟨c_all, hc_pos, hc_le, hc_small⟩
  have hall : ∀ (p : ℤ) (q : ℕ), 0 < q →
      c_all / (q : ℝ) ^ S.μ < |γ - (p : ℝ) / (q : ℝ)| := by
    intro p q hq_pos
    by_cases hlt : q < S.q₀
    · exact hc_small q hq_pos hlt p
    · have hge : S.q₀ ≤ q := le_of_not_gt hlt
      have hrpow_pos : (0 : ℝ) < (q : ℝ) ^ S.μ :=
        Real.rpow_pos_of_pos (by exact_mod_cast hq_pos) S.μ
      exact lt_of_le_of_lt
        (div_le_div_of_nonneg_right hc_le (le_of_lt hrpow_pos))
        (multiOrbitCubicSystem_sound_ge_q0 S p q hge)
  exact ⟨⟨c_all, hc_pos, hall⟩, ⟨{
    μ := S.μ
    c := c_all
    hc_pos := hc_pos
    hμ_ge_two := S.hμ_ge_two
    hμ_lt_base := S.hμ_lt_base
    hmeasure := hall
  }⟩⟩

/-! ## Part B. Hardened Cover / Height-Saving Mechanism Beyond Tame Conservation (`B88`) & Zero-Cover `Siegel` (`B89`) -/

/-- Normalized logarithmic discriminant `log |discr F| / [F : ℚ]` matching `AbcInequalityRelative` (`L27, L44`)
and `EffectiveMordellSharp` (`L100-101`). -/
def normLogDiscr (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ)

/-- Tame Radical–Discriminant Conservation Floor (`B88`):
for any finite extension of number fields `K/F` and `x ∈ F \ {0, 1}`,
`R_F(x) + d_F ≤ R_K(x) + d_K`. -/
def RadicalDiscriminantConservation : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (x : F) (_hx0 : x ≠ 0) (_hx1 : x ≠ 1),
    AbcInequalityRelative.AbcStatement.logarithmicRadical x + normLogDiscr F ≤
      AbcInequalityRelative.AbcStatement.logarithmicRadical (algebraMap F K x) + normLogDiscr K

/-- Zero-cover degree-3 `Siegel` fixed-slope `abc` baseline (`B89`):
`EffectiveMordellSharp.Statement` implies `AllFieldsAt (3^(2^420)) (3^(2^420)) (3^(2^420)) (2^55)`. -/
def ZeroCoverSiegelFixedSlopeAbc : Prop :=
  EffectiveMordellSharp.Statement →
    AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt
      ((3 : ℝ) ^ (2 ^ 420)) ((3 : ℝ) ^ (2 ^ 420)) (3 ^ 2 ^ 420) (2 ^ 55)

/-- Hardened Cover / Height-Saving Envelope Datum (closing Astra's `ProbeGap.negative_slope_fractional_degree`):
- Uses integer cover degree `m : ℕ` with `2 ≤ m` (forbidding fractional `m = 5 / 2`),
- Requires strictly positive base AND lifted radicals `0 < radF` and `0 < radK` (forbidding `radK = 0`),
- Requires nonnegative discriminant slopes `0 ≤ B_src` and `0 ≤ B_tgt` (forbidding `B_src = -2, B_tgt = -5`). -/
structure CoverSavingEnvelopeDatum where
  m : ℕ
  A_src : ℝ
  B_src : ℝ
  A_tgt : ℝ
  B_tgt : ℝ
  radF : ℝ
  discF : ℝ
  radK : ℝ
  discK : ℝ
  hBase : ℝ
  hLift : ℝ
  err : ℝ
  hm_nontrivial : 2 ≤ m
  hradF_pos : 0 < radF
  hradK_pos : 0 < radK
  hdiscF_nonneg : 0 ≤ discF
  hdiscK_nonneg : 0 ≤ discK
  hB_src_nonneg : 0 ≤ B_src
  hB_tgt_nonneg : 0 ≤ B_tgt
  hhBase_pos : 0 < hBase
  hhLift_pos : 0 < hLift
  herr_nonneg : 0 ≤ err
  hA_tgt_gt_one : 1 < A_tgt
  hA_strict_saving : A_tgt < A_src
  hconservation_floor : radF + discF ≤ radK + discK
  hheight_scale : hBase ≤ (m : ℝ) * hLift
  hsource_bound : hLift ≤ A_src * radK + B_src * discK + err
  hnet_slope_saving : (m : ℝ) * (A_src * radK + B_src * discK) ≤ A_tgt * radF + B_tgt * discF

/-- Hardened Number-Field Cover / Height-Saving Transfer Mechanism (closing Astra's `ProbeGap.projection`):
- Contains **ZERO** circular `impliesTargetAt` field!
- Enforces the genuine height-lifting inequality `absoluteLogHeight x ≤ [K : F] * absoluteLogHeight y`
  on every `x ∈ F \ {0, 1}`, together with full radical, discriminant, and degree-error transfer from
  a source fixed-slope hypothesis `AllFieldsAt A₀ B₀ C₀ E₀`.
- `coverSavingMechanism_sound` derives `AllFieldsAt (1 + 1 / (t + 1))` directly in the kernel! -/
structure NumberFieldCoverSavingMechanism (A₀ B₀ : ℝ) (C₀ E₀ t : ℕ) where
  B_out : ℕ
  C_out : ℕ
  E_out : ℕ
  hA₀_gt_target : 1 + 1 / ((t : ℝ) + 1) < A₀
  coverWitness :
    ∀ (F : Type) [Field F] [NumberField F] (x : F),
      x ≠ 0 → x ≠ 1 →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (y : K),
        2 ≤ Module.finrank F K ∧
        y ≠ 0 ∧ y ≠ 1 ∧
        AbcInequalityRelative.AbcStatement.absoluteLogHeight x ≤
          (Module.finrank F K : ℝ) * AbcInequalityRelative.AbcStatement.absoluteLogHeight y ∧
        (Module.finrank F K : ℝ) *
          (A₀ * AbcInequalityRelative.AbcStatement.logarithmicRadical y +
            B₀ * normLogDiscr K +
            (C₀ : ℝ) * (1 + Real.log (Module.finrank ℚ K : ℝ)) ^ E₀) ≤
          (1 + 1 / ((t : ℝ) + 1)) * AbcInequalityRelative.AbcStatement.logarithmicRadical x +
            (B_out : ℝ) * normLogDiscr F +
            (C_out : ℝ) * (1 + Real.log (Module.finrank ℚ F : ℝ)) ^ E_out

/-- Kernel Cover Transfer Theorem (`coverSavingMechanism_sound`):
derives `AllFieldsAt (1 + 1 / (t + 1)) B_out C_out E_out` from `NumberFieldCoverSavingMechanism`
and the source fixed-slope bound `AllFieldsAt A₀ B₀ C₀ E₀` with ZERO field-injected axioms! -/
theorem coverSavingMechanism_sound {A₀ B₀ : ℝ} {C₀ E₀ t : ℕ}
    (M : NumberFieldCoverSavingMechanism A₀ B₀ C₀ E₀ t)
    (hsrc : AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt A₀ B₀ C₀ E₀) :
    AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt
      (1 + 1 / ((t : ℝ) + 1)) (M.B_out : ℝ) M.C_out M.E_out := by
  intro F _ _ x hx0 hx1
  obtain ⟨K, hFK, hNFK, hAlg, y, hm_ge_two, hy0, hy1, hheight_lift, htransfer⟩ :=
    M.coverWitness F x hx0 hx1
  let _ : Field K := hFK
  let _ : NumberField K := hNFK
  let _ : Algebra F K := hAlg
  have hm_nonneg : (0 : ℝ) ≤ (Module.finrank F K : ℝ) := Nat.cast_nonneg _
  have hy_bound := hsrc K y hy0 hy1
  exact le_trans hheight_lift (le_trans (mul_le_mul_of_nonneg_left hy_bound hm_nonneg) htransfer)

/-- Exact gap statement between any fixed-slope `AllFieldsAt A₀ B₀ C₀ E₀` (`A₀ > 1`)
and `SlopeOneExplicit` / `SlopeTwoExplicit`. -/
def ExactFixedToSlopeOneGap (A₀ : ℝ) : Prop :=
  1 < A₀ →
    (∃ t₀ : ℕ, ∀ t ≥ t₀,
      1 + 1 / ((t : ℝ) + 1) < A₀ ∧
      ¬ ∃ C_add : ℝ, ∀ rad : ℝ, 0 < rad →
        A₀ * rad ≤ (1 + 1 / ((t : ℝ) + 1)) * rad + C_add) ∧
    (AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit →
      ∀ t : ℕ, ∃ B C E : ℕ,
        AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt
          (1 + 1 / ((t : ℝ) + 1)) (B : ℝ) C E) ∧
    (AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoExplicit →
      ∀ t : ℕ, ∃ C E : ℕ,
        AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt
          (2 + 1 / ((t : ℝ) + 1)) (2 + 1 / ((t : ℝ) + 1)) C E)

/-! ## Locked Target Propositions for `W5-05` v2 (`GATE_A_CONTRACTS_v2.md`) -/

/-- Locked Target 1 (`W5-05A` — Hardened Single-Orbit Cubic Floor & Archive `EffectiveRoth` Specialization):
Every `IsSingleRationalOrbitPullback` (with nonzero denominators!) on a degree-3 polynomial `f` obeys
`3 * h ≤ ∑ i, r i * d i`, AND `EffectiveRoth.Statement` specializes directly to `plasticCubicPoly`
(`β^3 - β - 1 = 0`) above `rothExplicitThreshold 3 n`. -/
def Target_W5_05_SingleOrbitAndArchiveRoth : Prop :=
  (∀ {m : ℕ} (f : Polynomial ℤ) (P : MvPolynomial (Fin m) ℤ) (r d : Fin m → ℕ)
      (h : ℕ) (num den : Fin m → Polynomial ℚ),
      f.natDegree = 3 →
      IsSingleRationalOrbitPullback f P r d h num den →
      3 * h ≤ ∑ i : Fin m, r i * d i) ∧
  (EffectiveRoth.Statement →
    ∀ (n : ℕ) (β : ℝ), Polynomial.aeval β plasticCubicPoly = 0 →
      ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
        (EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold 3 n : ℝ) *
          (1 + Real.log 3) ≤ Real.log (q : ℝ) →
        (q : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |β - (p : ℝ) / (q : ℝ)|)

/-- Locked Target 2A (`W5-05B₁` — Plastic Cubic Breakthrough Target):
Asserts BOTH a genuine hardened `MultiOrbitCubicSystem` on `plasticCubicPoly` AND the direct all-`q > 0`
irrationality inequality `∃ μ < 3 - 1/(2^26 * 3^54), 2 ≤ μ ∧ ∃ c > 0, ∀ p : ℤ, ∀ q : ℕ, 0 < q → c / q^μ < |β - p/q|`. -/
def Target_W5_05_PlasticCubicBreakthrough : Prop :=
  ∀ β : ℝ, IsIrreducibleCubicRoot plasticCubicPoly β →
    Nonempty (MultiOrbitCubicSystem plasticCubicPoly β bugeaudGyoryPlasticBaselineExp) ∧
    ∃ μ : ℝ, 2 ≤ μ ∧ μ < bugeaudGyoryPlasticBaselineExp ∧
      ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
        c / (q : ℝ) ^ μ < |β - (p : ℝ) / (q : ℝ)|

/-- Locked Target 2B (`W5-05B₂` — Pure Cubic `∛2` Breakthrough Target):
Asserts BOTH a genuine hardened `MultiOrbitCubicSystem` on `pureCubicPoly` AND the direct all-`q > 0`
irrationality inequality `∃ μ < 24321/10000, 2 ≤ μ ∧ ∃ c > 0, ∀ p : ℤ, ∀ q : ℕ, 0 < q → c / q^μ < |α - p/q|`. -/
def Target_W5_05_PureCubicBreakthrough : Prop :=
  ∀ α : ℝ, IsIrreducibleCubicRoot pureCubicPoly α →
    Nonempty (MultiOrbitCubicSystem pureCubicPoly α voutierPureBaselineExp) ∧
    ∃ μ : ℝ, 2 ≤ μ ∧ μ < voutierPureBaselineExp ∧
      ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
        c / (q : ℝ) ^ μ < |α - (p : ℝ) / (q : ℝ)|

/-- Locked Target 3 (`W5-05C` — Exact Fixed-Slope Gap, `B88` Conservation, `B89` Zero-Cover `Siegel` Bridge &
Symmetric-Slope Cover Obstruction):
Requires ALL FOUR substantive obligations:
1. `ExactFixedToSlopeOneGap A₀` for all `A₀ : ℝ`,
2. `RadicalDiscriminantConservation` (`B88`),
3. `ZeroCoverSiegelFixedSlopeAbc` (`B89`: `EffectiveMordellSharp.Statement → AllFieldsAt (3^(2^420)) ...`),
4. Symmetric-slope cover obstruction `A_src ≤ B_src → ¬ (B_tgt ≤ A_tgt)` on `CoverSavingEnvelopeDatum`. -/
def Target_W5_05_CoverConservationAndSlopeGap : Prop :=
  (∀ A₀ : ℝ, ExactFixedToSlopeOneGap A₀) ∧
  RadicalDiscriminantConservation ∧
  ZeroCoverSiegelFixedSlopeAbc ∧
  (∀ D : CoverSavingEnvelopeDatum, D.A_src ≤ D.B_src → ¬ (D.B_tgt ≤ D.A_tgt))

/-- Locked Target 4 (`W5-05D` — Clean Non-Circular Cover Transfer Target from `EffectiveMordellSharp.Statement`):
Derives a family of non-circular `NumberFieldCoverSavingMechanism` witnesses for every `t : ℕ` and
concludes `AllFieldsAt (1 + 1 / (t + 1))` across all `t : ℕ` from `EffectiveMordellSharp.Statement`. -/
def Target_W5_05_CoverSlopeOneTransfer : Prop :=
  EffectiveMordellSharp.Statement →
    (∀ t : ℕ, Nonempty (NumberFieldCoverSavingMechanism
      ((3 : ℝ) ^ (2 ^ 420)) ((3 : ℝ) ^ (2 ^ 420)) (3 ^ (2 ^ 420)) (2 ^ 55) t)) ∧
    (∀ t : ℕ, ∃ B C E : ℕ,
      AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt
        (1 + 1 / ((t : ℝ) + 1)) (B : ℝ) C E)

/-- Named Admissible Obstruction Target (`W5-05E` — Diagonal / Isotropic Bivariate Floor Obstruction):
For every irreducible cubic `(f, γ)` and EVERY bivariate polynomial `P ∈ ℤ[X₀, X₁]` NOT divisible by
`X₀ - X₁` (`¬ IsDivisibleByLinearDiff P`), the diagonal restriction `P(T, T) ∈ ℤ[T]` is nonzero, so
isotropic order-`h` vanishing (`|P(u₀, u₁)| ≤ C (|u₀ - γ| + |u₁ - γ|)^h` on `|uᵢ - γ| ≤ 1`) forces
`3 * h ≤ r₀ + r₁` (proving why anisotropic multi-scale contact `h₀ ≠ h₁` or `m ≥ 3` is necessary!). -/
def Target_W5_05_IsotropicBivariateObstruction : Prop :=
  ∀ (f : Polynomial ℤ) (γ : ℝ), IsIrreducibleCubicRoot f γ →
    ∀ (P : MvPolynomial (Fin 2) ℤ) (r : Fin 2 → ℕ) (h : ℕ) (C : ℝ),
      ¬ IsDivisibleByLinearDiff P →
      (∀ a ∈ P.support, ∀ i, a i ≤ r i) →
      0 < C →
      (∀ u : Fin 2 → ℝ, (∀ i, |u i - γ| ≤ 1) →
        |MvPolynomial.aeval u P| ≤ C * (∑ i : Fin 2, |u i - γ|) ^ h) →
      3 * h ≤ r 0 + r 1

/-! ## Compiled Regression Rejection Theorems Against Astra's v1 Exploits -/

/-- Regression Rejection #1 (`rejects_astra_zero_denom_rational_map`):
Astra's `ProbeSingle.fake_rational_map` (`den = fun _ => 0`) is strictly rejected in v2! -/
theorem rejects_astra_zero_denom_rational_map
    {m : ℕ} (hm : 1 ≤ m) (f : Polynomial ℤ) (P : MvPolynomial (Fin m) ℤ)
    (r d : Fin m → ℕ) (h : ℕ) (num : Fin m → Polynomial ℚ) :
    ¬ IsSingleRationalOrbitPullback f P r d h num (fun _ => 0) := by
  intro hp
  exact hp.2.1 ⟨0, hm⟩ rfl

/-- Regression Rejection #2 (`rejects_astra_cubic_cheat_t_t_plus_one`):
Closes Astra's `CubicCheat` (`P = X₀ - X₁`, `X₀ - X₁ + 1`, `pVec = ![p, p+q]`, `qVec = ![q, q]`):
1. `X₀ - X₁` and `X₀ - X₁ + 1` satisfy `IsDivisibleByLinearDiff`, so NO `MultiOrbitCubicDatum`
   can ever use `P = X₀ - X₁` or `P = X₀ - X₁ + 1`!
2. Astra's single-orbit shift `pVec = ![p, p + q]`, `qVec = ![q, q]` (`t ↦ (t, t + 1)`) NEVER
   satisfies `MultiOrbitCubicDatum` for ANY `(f, γ, p, q)` (`0 < q`)!
3. Any polynomial whose primary specialization `P(X₀, p₁/q₁, ...)` collapses to degree `0`
   (wiping out `X₀ = p/q`) is strictly rejected! -/
theorem rejects_astra_cubic_cheat_t_t_plus_one :
    (∀ (f : Polynomial ℤ) (γ : ℝ),
      ¬ ∃ D : MultiOrbitCubicDatum 2 f γ,
        D.P = MvPolynomial.X 0 - MvPolynomial.X 1) ∧
    (∀ (f : Polynomial ℤ) (γ : ℝ),
      ¬ ∃ D : MultiOrbitCubicDatum 2 f γ,
        D.P = MvPolynomial.X 0 - MvPolynomial.X 1 + 1) ∧
    (∀ (f : Polynomial ℤ) (γ : ℝ) (p : ℤ) (q : ℕ), 0 < q →
      ¬ ∃ D : MultiOrbitCubicDatum 2 f γ,
        D.pVec = ![p, p + (q : ℤ)] ∧ D.qVec = ![q, q]) ∧
    (∀ {m : ℕ} (f : Polynomial ℤ) (γ : ℝ),
      ¬ ∃ D : MultiOrbitCubicDatum m f γ,
        (primaryUnivariateSpecialization D.P D.pVec D.qVec).natDegree = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f γ ⟨D, hP⟩
    apply D.hnot_linear_diff
    refine ⟨0, 1, 0, by decide, ?_⟩
    rw [hP]
    refine ⟨1, ?_⟩
    simp
  · intro f γ ⟨D, hP⟩
    apply D.hnot_linear_diff
    refine ⟨0, 1, -1, by decide, ?_⟩
    rw [hP]
    refine ⟨1, ?_⟩
    simp [sub_neg_eq_add]
  · intro f γ p q hq ⟨D, hpVec, hqVec⟩
    have h0 := D.hcoords_near 0
    have h1 := D.hcoords_near 1
    rw [hpVec, hqVec] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hshift : ((p + (q : ℤ) : ℤ) : ℝ) / (q : ℝ) = (p : ℝ) / (q : ℝ) + 1 := by
      push_cast
      field_simp [hq_ne]
    rw [hshift] at h1
    have hdiff :
        (1 : ℝ) = (((p : ℝ) / (q : ℝ) + 1) - γ) - ((p : ℝ) / (q : ℝ) - γ) := by ring
    have habs : (1 : ℝ) ≤ |((p : ℝ) / (q : ℝ) + 1) - γ| + |(p : ℝ) / (q : ℝ) - γ| := by
      have h := abs_sub (((p : ℝ) / (q : ℝ) + 1) - γ) ((p : ℝ) / (q : ℝ) - γ)
      rw [← hdiff, abs_one] at h
      exact h
    linarith
  · intro m f γ ⟨D, hdeg0⟩
    have h1 := D.hprimary_nonconst
    omega

/-- Regression Rejection #3 (`rejects_astra_cover_exploits`):
Closes Astra's `ProbeGap.negative_slope_fractional_degree` AND `ProbeGap.projection`:
1. `CoverSavingEnvelopeDatum` rejects negative `B_src`, negative `B_tgt`, zero `radK`, zero `radF`,
   trivial covers `m ≤ 1`, and symmetric-slope covers `A_src ≤ B_src ∧ B_tgt ≤ A_tgt`.
2. In `NumberFieldCoverSavingMechanism`, no positive-height base point `0 < absoluteLogHeight x`
   can ever be paired with a zero-height lifted point `absoluteLogHeight y = 0`! -/
theorem rejects_astra_cover_exploits :
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.m ≤ 1) ∧
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.radF = 0) ∧
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.radK = 0) ∧
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.B_src < 0 ∨ C.B_tgt < 0) ∧
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.A_src ≤ C.B_src ∧ C.B_tgt ≤ C.A_tgt) ∧
    (∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
        (x : F) (y : K),
        0 < AbcInequalityRelative.AbcStatement.absoluteLogHeight x →
        AbcInequalityRelative.AbcStatement.absoluteLogHeight y = 0 →
        ¬ (AbcInequalityRelative.AbcStatement.absoluteLogHeight x ≤
            (Module.finrank F K : ℝ) * AbcInequalityRelative.AbcStatement.absoluteLogHeight y)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨C, hm⟩
    have h2 := C.hm_nontrivial
    omega
  · rintro ⟨C, hradF⟩
    linarith [C.hradF_pos]
  · rintro ⟨C, hradK⟩
    linarith [C.hradK_pos]
  · rintro ⟨C, hB | hB⟩
    · linarith [C.hB_src_nonneg]
    · linarith [C.hB_tgt_nonneg]
  · rintro ⟨C, hAB_src, hBA_tgt⟩
    have hA_src_pos : 0 < C.A_src := by linarith [C.hA_tgt_gt_one, C.hA_strict_saving]
    have hm_ge_two : (2 : ℝ) ≤ (C.m : ℝ) := by exact_mod_cast C.hm_nontrivial
    have hm_pos : (0 : ℝ) < (C.m : ℝ) := by linarith
    have hsum_K : C.A_src * (C.radK + C.discK) ≤ C.A_src * C.radK + C.B_src * C.discK := by
      nlinarith [C.hdiscK_nonneg]
    have hsum_F : C.A_src * (C.radF + C.discF) ≤ C.A_src * (C.radK + C.discK) :=
      mul_le_mul_of_nonneg_left C.hconservation_floor (le_of_lt hA_src_pos)
    have hscaled : 2 * (C.A_src * (C.radF + C.discF)) ≤
        (C.m : ℝ) * (C.A_src * C.radK + C.B_src * C.discK) := by
      have hnonneg : 0 ≤ C.A_src * (C.radF + C.discF) :=
        mul_nonneg (le_of_lt hA_src_pos) (by linarith [C.hradF_pos, C.hdiscF_nonneg])
      calc
        2 * (C.A_src * (C.radF + C.discF))
          ≤ (C.m : ℝ) * (C.A_src * (C.radF + C.discF)) :=
            mul_le_mul_of_nonneg_right hm_ge_two hnonneg
        _ ≤ (C.m : ℝ) * (C.A_src * C.radK + C.B_src * C.discK) :=
            mul_le_mul_of_nonneg_left (le_trans hsum_F hsum_K) (le_of_lt hm_pos)
    have hupper : C.A_tgt * C.radF + C.B_tgt * C.discF ≤ C.A_tgt * (C.radF + C.discF) := by
      nlinarith [C.hdiscF_nonneg]
    have hstrict : C.A_tgt * (C.radF + C.discF) < 2 * (C.A_src * (C.radF + C.discF)) := by
      nlinarith [C.hA_strict_saving, C.hA_tgt_gt_one, C.hradF_pos, C.hdiscF_nonneg]
    linarith [C.hnet_slope_saving]
  · intro F K _ _ _ _ _ x y hx_pos hy_zero hle
    rw [hy_zero, mul_zero] at hle
    linarith

/-! ## Layer-2 Non-Vacuity Satisfier at Actual Irreducible Cubic Root `γ = ∛2` (`0` `sorry`) -/

/-- Genuine bivariate Thue–Padé cubic auxiliary polynomial `2 X₁³ - 3 X₀ X₁² + 2` for `pureCubicPoly` (`X³ - 2`),
satisfying `r = (1, 3)`, `hVec = (1, 2)`, `1/1 + 3/2 = 5/2 < 3`, and `¬ IsDivisibleByLinearDiff`. -/
def thuePurePadePoly : MvPolynomial (Fin 2) ℤ :=
  2 * (MvPolynomial.X 1) ^ 3 - 3 * (MvPolynomial.X 0) * (MvPolynomial.X 1) ^ 2 + 2

private theorem thuePurePadePoly_ne_zero : thuePurePadePoly ≠ 0 := by
  intro h
  have hev : MvPolynomial.eval (![0, 0] : Fin 2 → ℤ) thuePurePadePoly = 0 := by
    rw [h, map_zero]
  simp [thuePurePadePoly] at hev

private theorem thuePurePadePoly_not_linear_diff : ¬ IsDivisibleByLinearDiff thuePurePadePoly := by
  rintro ⟨i, j, c, hij, qPoly, hq⟩
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · simp only [Fin.zero_eta, Fin.mk_one] at hq
    have hev := congrArg (MvPolynomial.eval (![c, 0] : Fin 2 → ℚ)) hq
    simp [thuePurePadePoly] at hev
  · simp only [Fin.mk_one, Fin.zero_eta] at hq
    have hev := congrArg (MvPolynomial.eval (![-c, 0] : Fin 2 → ℚ)) hq
    simp [thuePurePadePoly] at hev
  · exact hij rfl

private theorem thuePurePadePoly_eq_monomials :
    thuePurePadePoly =
      MvPolynomial.monomial (Finsupp.single 1 3) 2 -
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 3 +
        MvPolynomial.monomial 0 2 := by
  dsimp [thuePurePadePoly]
  have hm1 : (2 * (MvPolynomial.X (1 : Fin 2)) ^ 3 : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single 1 3) 2 := by
    rw [← map_ofNat MvPolynomial.C 2, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one]
  have hm2 : (3 * (MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.X (1 : Fin 2)) ^ 2 :
      MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 3 := by
    rw [mul_assoc, ← map_ofNat MvPolynomial.C 3, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial]
    norm_num
  have hm3 : (2 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial 0 2 := rfl
  rw [hm1, hm2]
  rfl

private theorem thuePurePadePoly_support_sub :
    thuePurePadePoly.support ⊆
      ({Finsupp.single 1 3,
        Finsupp.single 0 1 + Finsupp.single 1 2,
        0} : Finset (Fin 2 →₀ ℕ)) := by
  intro a ha
  have hne : thuePurePadePoly.coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha
  have hadd_coeff :
      ∀ (p q : MvPolynomial (Fin 2) ℤ), (p + q).coeff a = p.coeff a + q.coeff a :=
    fun _ _ => rfl
  rw [thuePurePadePoly_eq_monomials, hadd_coeff, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hne
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : Finsupp.single (1 : Fin 2) 3 = a
  · exact Or.inl h1.symm
  · by_cases h2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2 = a
    · exact Or.inr (Or.inl h2.symm)
    · by_cases h3 : (0 : Fin 2 →₀ ℕ) = a
      · exact Or.inr (Or.inr h3.symm)
      · simp [h1, h2, h3] at hne

private theorem thuePurePadePoly_coeff_eval :
    thuePurePadePoly.coeff (Finsupp.single 1 3) = 2 ∧
    thuePurePadePoly.coeff (Finsupp.single 0 1 + Finsupp.single 1 2) = -3 ∧
    thuePurePadePoly.coeff 0 = 2 := by
  have h12 : (Finsupp.single (1 : Fin 2) 3) ≠ (Finsupp.single 0 1 + Finsupp.single 1 2) := by
    intro h
    have hv := congrArg (fun f => f 0) h
    simp at hv
  have h13 : (Finsupp.single (1 : Fin 2) 3) ≠ 0 := by
    intro h
    have hv := congrArg (fun f => f 1) h
    simp at hv
  have h23 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2) ≠ 0 := by
    intro h
    have hv := congrArg (fun f => f 0) h
    simp at hv
  rw [thuePurePadePoly_eq_monomials]
  refine ⟨?_, ?_, ?_⟩
  · simp [MvPolynomial.coeff_monomial, h12.symm]
  · simp [MvPolynomial.coeff_monomial, h12]
  · simp [MvPolynomial.coeff_monomial, h13, h23]

/-- Layer-2 Satisfier (`stub_satisfier_check`):
Proves that BOTH:
1. An actual irreducible cubic root `γ` of `pureCubicPoly` (`X³ - 2`) exists AND inhabits the
   hardened `MultiOrbitCubicDatum 2 pureCubicPoly γ` via `thuePurePadePoly` at `(5/4, 63/50)`, AND
2. The hardened `CoverSavingEnvelopeDatum` (`m = 2 : ℕ`, positive base and lifted radicals,
   nonnegative slopes) is genuinely inhabited! -/
theorem stub_satisfier_check :
    (∃ γ : ℝ, IsIrreducibleCubicRoot pureCubicPoly γ ∧
      Nonempty (MultiOrbitCubicDatum 2 pureCubicPoly γ)) ∧
    Nonempty CoverSavingEnvelopeDatum := by
  constructor
  · have hpure_deg : pureCubicPoly.natDegree = 3 := by
      unfold pureCubicPoly
      compute_degree!
    have hpure_irred : Irreducible (pureCubicPoly.map (Int.castRingHom ℚ)) := by
      have noCube (b : ℚ) : b ^ 3 ≠ 2 := by
        intro h
        have e := congrArg (padicValRat 2) h
        rw [padicValRat.pow] at e
        have htwo : padicValRat 2 2 = 1 := padicValRat.self (by decide : 1 < 2)
        rw [htwo] at e
        omega
      simpa [pureCubicPoly, Polynomial.C_ofNat] using
        (X_pow_sub_C_irreducible_of_prime (p := 3) (by decide) noCube)
    let fn : ℝ → ℝ := fun x => x ^ 3 - 2
    obtain ⟨γ, hγ_mem, hγ_eq⟩ := intermediate_value_Icc
      (f := fn) (a := (12599 : ℝ) / 10000) (b := (63 : ℝ) / 50)
      (by norm_num) (by fun_prop)
      (show (0 : ℝ) ∈ Set.Icc (fn (12599 / 10000)) (fn (63 / 50)) by norm_num [fn])
    have hγ_cubed : γ ^ 3 = 2 := by
      dsimp [fn] at hγ_eq
      linarith
    have htwo_eval : Polynomial.aeval γ (2 : Polynomial ℤ) = (2 : ℝ) := by
      rw [show (2 : Polynomial ℤ) = 1 + 1 by norm_num, map_add, map_one]
      norm_num
    have hcubic : IsIrreducibleCubicRoot pureCubicPoly γ :=
      ⟨hpure_deg, hpure_irred, by simpa [pureCubicPoly, fn, htwo_eval] using hγ_eq⟩
    refine ⟨γ, hcubic, ⟨{
      hcubic := hcubic
      hm_ge_two := by decide
      P := thuePurePadePoly
      hP_ne_zero := thuePurePadePoly_ne_zero
      hnot_linear_diff := thuePurePadePoly_not_linear_diff
      r := ![1, 3]
      hr_pos := by intro i; fin_cases i <;> decide
      hdeg_exact := by
        obtain ⟨hc1, hc2, _⟩ := thuePurePadePoly_coeff_eval
        intro i
        fin_cases i
        · apply le_antisymm
          · rw [MvPolynomial.degreeOf_eq_sup]
            apply Finset.sup_le
            intro a ha
            have hmem := thuePurePadePoly_support_sub ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl <;> simp
          · rw [MvPolynomial.degreeOf_eq_sup]
            let m2 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
            have hmem : m2 ∈ thuePurePadePoly.support :=
              MvPolynomial.mem_support_iff.mpr (by dsimp [m2]; omega)
            calc
              1 = m2 0 := by simp [m2]
              _ ≤ thuePurePadePoly.support.sup (fun s => s 0) :=
                Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hmem
        · apply le_antisymm
          · rw [MvPolynomial.degreeOf_eq_sup]
            apply Finset.sup_le
            intro a ha
            have hmem := thuePurePadePoly_support_sub ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl <;> simp
          · rw [MvPolynomial.degreeOf_eq_sup]
            let m1 : Fin 2 →₀ ℕ := Finsupp.single 1 3
            have hmem : m1 ∈ thuePurePadePoly.support :=
              MvPolynomial.mem_support_iff.mpr (by dsimp [m1]; omega)
            calc
              3 = m1 1 := by simp [m1]
              _ ≤ thuePurePadePoly.support.sup (fun s => s 1) :=
                Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hmem
      hdeg_le := by
        intro a ha i
        have hmem := thuePurePadePoly_support_sub ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> (fin_cases i <;> simp)
      hVec := ![1, 2]
      hh_pos := by intro i; fin_cases i <;> decide
      hdiag_zero := by
        simp only [thuePurePadePoly, map_add, map_sub, map_mul, map_pow,
          MvPolynomial.aeval_X, map_ofNat]
        linarith [hγ_cubed]
      hratio_sum_lt_three := by
        simp [Fin.sum_univ_two]
        norm_num
      coeffL1Budget := 7
      hcoeff_budget := by
        classical
        obtain ⟨hc1, hc2, hc3⟩ := thuePurePadePoly_coeff_eval
        let m1 : Fin 2 →₀ ℕ := Finsupp.single 1 3
        let m2 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
        let m3 : Fin 2 →₀ ℕ := 0
        have h12 : m1 ≠ m2 := by
          intro h; have hv := congrArg (fun f => f 0) h; simp [m1, m2] at hv
        have h13 : m1 ≠ m3 := by
          intro h; have hv := congrArg (fun f => f 1) h; simp [m1, m3] at hv
        have h23 : m2 ≠ m3 := by
          intro h; have hv := congrArg (fun f => f 0) h; simp [m2, m3] at hv
        calc
          ∑ a ∈ thuePurePadePoly.support, |(thuePurePadePoly.coeff a : ℝ)|
            ≤ ∑ a ∈ ({m1, m2, m3} : Finset (Fin 2 →₀ ℕ)), |(thuePurePadePoly.coeff a : ℝ)| :=
              Finset.sum_le_sum_of_subset_of_nonneg thuePurePadePoly_support_sub
                (fun _ _ _ => abs_nonneg _)
          _ = 7 := by
            rw [Finset.sum_insert (by simp [h12, h13]),
              Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
            dsimp [m1, m2, m3]
            rw [hc1, hc2, hc3]
            norm_num
      C_arch := 27
      hC_arch_pos := by norm_num
      harch_contact := by
        intro u hu
        have hγ_lo : (12599 : ℝ) / 10000 ≤ γ := hγ_mem.1
        have hγ_hi : γ ≤ (63 : ℝ) / 50 := hγ_mem.2
        have hu1_bound := abs_le.mp (hu 1)
        have hu1_abs : |u 1| ≤ 3 := by
          rw [abs_le]
          constructor <;> linarith
        have h2u1_abs : |2 * u 1 + γ| ≤ 8 := by
          rw [abs_le]
          constructor <;> linarith
        have heval_eq :
            MvPolynomial.aeval u thuePurePadePoly =
              (2 * u 1 + γ) * (u 1 - γ) ^ 2 - 3 * (u 1) ^ 2 * (u 0 - γ) := by
          simp only [thuePurePadePoly, map_add, map_sub, map_mul, map_pow,
            MvPolynomial.aeval_X, map_ofNat]
          linear_combination -hγ_cubed
        rw [heval_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_one]
        have hsq_u1 : |u 1| ^ 2 ≤ 9 := by nlinarith [abs_nonneg (u 1)]
        have hterm1 : |(2 * u 1 + γ) * (u 1 - γ) ^ 2| ≤ 8 * |u 1 - γ| ^ 2 := by
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_right h2u1_abs (sq_nonneg _)
        have hterm2 : |3 * (u 1) ^ 2 * (u 0 - γ)| ≤ 27 * |u 0 - γ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow]
          nlinarith [abs_nonneg (u 0 - γ)]
        have htri := abs_sub ((2 * u 1 + γ) * (u 1 - γ) ^ 2) (3 * (u 1) ^ 2 * (u 0 - γ))
        have habs_sq : |u 1 - γ| ^ 2 ≥ 0 := sq_nonneg _
        linarith [abs_nonneg (u 0 - γ)]
      pVec := ![5, 63]
      qVec := ![4, 50]
      hq_pos := by intro i; fin_cases i <;> decide
      hcoords_near := by
        have hγ_lo : (12599 : ℝ) / 10000 ≤ γ := hγ_mem.1
        have hγ_hi : γ ≤ (63 : ℝ) / 50 := hγ_mem.2
        intro i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          norm_num
          rw [abs_le]
          constructor <;> linarith
        · simp only [Fin.mk_one, Matrix.cons_val_one]
          norm_num
          rw [abs_le]
          constructor <;> linarith
      hdistinct_from_primary := by
        intro i hi
        fin_cases i
        · exact (hi rfl).elim
        · norm_num
      hprimary_nonconst := by
        by_contra hlt
        have hdeg0 :
            (primaryUnivariateSpecialization thuePurePadePoly ![5, 63] ![4, 50]).natDegree = 0 := by
          omega
        have heqC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hev :
            Polynomial.eval 0 (primaryUnivariateSpecialization thuePurePadePoly ![5, 63] ![4, 50]) =
              Polynomial.eval 1 (primaryUnivariateSpecialization thuePurePadePoly ![5, 63] ![4, 50]) := by
          rw [heqC]
          simp
        simp only [primaryUnivariateSpecialization, thuePurePadePoly,
          map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X] at hev
        norm_num at hev
      heval_ne_zero := by
        simp only [thuePurePadePoly, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X]
        norm_num
      denomScale := 500000
      hdenom_pos := by decide
      hdenom_le_prod := by
        simp [Fin.prod_univ_two]
      hinteg_witness := by
        refine ⟨23626, by decide, ?_⟩
        simp only [thuePurePadePoly, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X]
        norm_num
      haux_tail_small := by
        have hγ_lo : (12599 : ℝ) / 10000 ≤ γ := hγ_mem.1
        have hγ_hi : γ ≤ (63 : ℝ) / 50 := hγ_mem.2
        have herase : (Finset.univ.erase (0 : Fin 2)) = ({1} : Finset (Fin 2)) := by decide
        change (500000 : ℝ) * 27 *
          (∑ i ∈ Finset.univ.erase (0 : Fin 2),
            |((![5, 63] : Fin 2 → ℤ) i : ℝ) / ((![4, 50] : Fin 2 → ℕ) i : ℝ) - γ| ^
              ((![1, 2] : Fin 2 → ℕ) i)) < 1 / 2
        rw [herase, Finset.sum_singleton]
        have hval :
            |((![5, 63] : Fin 2 → ℤ) 1 : ℝ) / ((![4, 50] : Fin 2 → ℕ) 1 : ℝ) - γ| ^
              ((![1, 2] : Fin 2 → ℕ) 1) = |(63 : ℝ) / 50 - γ| ^ 2 := by
          norm_num
        rw [hval]
        have hdiff_le : |(63 : ℝ) / 50 - γ| ≤ 1 / 10000 := by
          rw [abs_le]
          constructor <;> linarith
        have hsq_le : |(63 : ℝ) / 50 - γ| ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
        nlinarith
    }⟩⟩
  · refine ⟨{
      m := 2
      A_src := 4
      B_src := 1 / 7
      A_tgt := 3 / 2
      B_tgt := 2
      radF := 2
      discF := 0
      radK := 1 / 4
      discK := 7 / 4
      hBase := 5 / 2
      hLift := 5 / 4
      err := 0
      hm_nontrivial := by decide
      hradF_pos := by norm_num
      hradK_pos := by norm_num
      hdiscF_nonneg := by norm_num
      hdiscK_nonneg := by norm_num
      hB_src_nonneg := by norm_num
      hB_tgt_nonneg := by norm_num
      hhBase_pos := by norm_num
      hhLift_pos := by norm_num
      herr_nonneg := by norm_num
      hA_tgt_gt_one := by norm_num
      hA_strict_saving := by norm_num
      hconservation_floor := by norm_num
      hheight_scale := by norm_num
      hsource_bound := by norm_num
      hnet_slope_saving := by norm_num
    }⟩

/-- Combined Layer-2 Falsifier (`stub_falsifier_check`). -/
theorem stub_falsifier_check :
    (∀ (f : Polynomial ℤ) (P : MvPolynomial (Fin 1) ℤ) (r d : Fin 1 → ℕ)
      (h : ℕ) (num : Fin 1 → Polynomial ℚ),
      ¬ IsSingleRationalOrbitPullback f P r d h num (fun _ => 0)) ∧
    (∀ (f : Polynomial ℤ) (γ : ℝ),
      ¬ ∃ D : MultiOrbitCubicDatum 2 f γ,
        D.P = MvPolynomial.X 0 - MvPolynomial.X 1) ∧
    (∀ (f : Polynomial ℤ) (γ : ℝ) (p : ℤ) (q : ℕ), 0 < q →
      ¬ ∃ D : MultiOrbitCubicDatum 2 f γ,
        D.pVec = ![p, p + (q : ℤ)] ∧ D.qVec = ![q, q]) ∧
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.radK = 0 ∨ C.B_src < 0 ∨ C.B_tgt < 0) ∧
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.A_src ≤ C.B_src ∧ C.B_tgt ≤ C.A_tgt) := by
  refine ⟨?_, rejects_astra_cubic_cheat_t_t_plus_one.1,
    rejects_astra_cubic_cheat_t_t_plus_one.2.2.1, ?_, rejects_astra_cover_exploits.2.2.2.2.1⟩
  · intro f P r d h num
    exact rejects_astra_zero_denom_rational_map (by decide) f P r d h num
  · rintro ⟨C, hradK | hBs | hBt⟩
    · exact rejects_astra_cover_exploits.2.2.1 ⟨C, hradK⟩
    · exact rejects_astra_cover_exploits.2.2.2.1 ⟨C, Or.inl hBs⟩
    · exact rejects_astra_cover_exploits.2.2.2.1 ⟨C, Or.inr hBt⟩

/-- Standard checklist aliases (`tools/spec_integrity_checklist.md` Rule 3). -/
theorem exists_nontrivial_satisfier :
    (∃ γ : ℝ, IsIrreducibleCubicRoot pureCubicPoly γ ∧
      Nonempty (MultiOrbitCubicDatum 2 pureCubicPoly γ)) ∧
    Nonempty CoverSavingEnvelopeDatum :=
  stub_satisfier_check

theorem exists_counterexample_without_key_hyp :
    (∀ (f : Polynomial ℤ) (P : MvPolynomial (Fin 1) ℤ) (r d : Fin 1 → ℕ)
      (h : ℕ) (num : Fin 1 → Polynomial ℚ),
      ¬ IsSingleRationalOrbitPullback f P r d h num (fun _ => 0)) ∧
    (∀ (f : Polynomial ℤ) (γ : ℝ),
      ¬ ∃ D : MultiOrbitCubicDatum 2 f γ,
        D.P = MvPolynomial.X 0 - MvPolynomial.X 1) ∧
    (∀ (f : Polynomial ℤ) (γ : ℝ) (p : ℤ) (q : ℕ), 0 < q →
      ¬ ∃ D : MultiOrbitCubicDatum 2 f γ,
        D.pVec = ![p, p + (q : ℤ)] ∧ D.qVec = ![q, q]) ∧
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.radK = 0 ∨ C.B_src < 0 ∨ C.B_tgt < 0) ∧
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.A_src ≤ C.B_src ∧ C.B_tgt ≤ C.A_tgt) :=
  stub_falsifier_check

end GateA_W5_05_v2
