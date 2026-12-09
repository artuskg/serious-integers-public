import Mathlib
import AbcInequalityRelative
import EffectiveMordellSharp
import EffectiveRoth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Gate-A Locked Specification: `W5-05` (Front 1 Multi-Scale Cubic & Slope-One Beyond Tame Conservation)

Author: Carbon (Gemini 4 Carbon) — Gate A Pre-Dispatch Cross-Family Specification Lock
Protocol: 4-Layer Specification Integrity Protocol (`tools/spec_integrity_checklist.md`)

Directly imports unmodified:
- `AbcInequalityRelative`
- `EffectiveMordellSharp`
- `EffectiveRoth`

Zero `sorry`, zero `admit`, zero custom `axiom`, zero reference to `*.statement`.
`GPT-6-Pro` (`W5-05`) MUST import or include this specification verbatim with ZERO edits to any
definition or structure below, and prove the locked target theorem signatures in
`GATE_A_CONTRACTS.md`.
-/

noncomputable section

namespace GateA_W5_05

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

/-- Honest effective irrationality measure strictly below baseline `μ₀`:
requires `0 < c`, `1 ≤ q₀`, `2 ≤ μ < μ₀`, and `c * q^(-μ) < |γ - p/q|` for all `p : ℤ` and `q ≥ q₀`.
Explicitly rules out `c ≤ 0` vacuity and impossible sub-Dirichlet `μ < 2`. -/
structure HonestIrrationalityGain (γ μ₀ : ℝ) where
  μ : ℝ
  c : ℝ
  q₀ : ℕ
  hc_pos : 0 < c
  hq₀_pos : 1 ≤ q₀
  hμ_ge_two : 2 ≤ μ
  hμ_lt_base : μ < μ₀
  hmeasure : ∀ (p : ℤ) (q : ℕ), q₀ ≤ q →
    c * (q : ℝ) ^ (-μ) < |γ - (p : ℝ) / (q : ℝ)|

/-- Cleared univariate polynomial produced by pulling back `P : MvPolynomial (Fin m) ℤ`
of multidegree `≤ r` along a single rational curve `T ↦ (numᵢ(T) / denᵢ(T))`. -/
def clearedRationalOrbit {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (r : Fin m → ℕ)
    (num den : Fin m → Polynomial ℚ) : Polynomial ℚ :=
  ∑ a ∈ P.support,
    Polynomial.C (P.coeff a : ℚ) *
      ∏ i : Fin m, (num i) ^ (a i) * (den i) ^ (r i - a i)

/-- Predicate recording single-rational-orbit degree/contact `≥ 3` collapse (`B85`):
a fixed rational map tuple `(num, den)` of component degrees `≤ d` whose cleared pullback `N(T)`
is nonzero and divisible by `f(T)^h` necessarily obeys `3 * h ≤ ∑ i, r i * d i`. -/
def IsSingleRationalOrbitPullback {m : ℕ}
    (f : Polynomial ℤ) (P : MvPolynomial (Fin m) ℤ) (r d : Fin m → ℕ)
    (h : ℕ) (num den : Fin m → Polynomial ℚ) : Prop :=
  (∀ a ∈ P.support, ∀ i, a i ≤ r i) ∧
  (∀ i, (num i).natDegree ≤ d i ∧ (den i).natDegree ≤ d i) ∧
  clearedRationalOrbit P r num den ≠ 0 ∧
  (f.map (Int.castRingHom ℚ)) ^ h ∣ clearedRationalOrbit P r num den

/-- Anti-vacuity `m`-variable auxiliary polynomial and evaluation certificate at `(γ, μ₀)`:
- Explicitly rules out `P = 0` (`hP_ne_zero`), univariate collapse (`2 ≤ m`), and zero multiplicity (`1 ≤ h`).
- Enforces honest diagonal order-`h` vanishing via the local archimedean Taylor remainder bound
  `|P(u)| ≤ C_arch * (∑ᵢ |uᵢ - γ|)^h` on `|uᵢ - γ| ≤ 1` (`harch_contact`), preventing fake inflated `h`.
- Enforces non-vanishing rational evaluation (`heval_ne_zero`) across genuinely distinct rational
  coordinates (`hdistinct_orbits`), ruling out diagonal `(p/q, ..., p/q)` collapse.
- Requires explicit positive denominator and archimedean gain exponents whose ratio
  `denomExp / archGainExp` lies in `[2, μ₀)` and strictly beats the single-orbit cubic floor `< 3`. -/
structure MultiOrbitCubicDatum (m : ℕ) (γ μ₀ : ℝ) where
  hm_ge_two : 2 ≤ m
  P : MvPolynomial (Fin m) ℤ
  hP_ne_zero : P ≠ 0
  r : Fin m → ℕ
  hr_pos : ∀ i, 1 ≤ r i
  hdeg_le : ∀ a ∈ P.support, ∀ i, a i ≤ r i
  h : ℕ
  hh_pos : 1 ≤ h
  hdiag_zero : MvPolynomial.aeval (fun _ : Fin m => γ) P = 0
  coeffL1Budget : ℝ
  hcoeff_budget : (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ coeffL1Budget
  C_arch : ℝ
  hC_arch_pos : 0 < C_arch
  harch_contact : ∀ u : Fin m → ℝ, (∀ i, |u i - γ| ≤ 1) →
    |MvPolynomial.aeval u P| ≤ C_arch * (∑ i : Fin m, |u i - γ|) ^ h
  pVec : Fin m → ℤ
  qVec : Fin m → ℕ
  hq_pos : ∀ i, 1 ≤ qVec i
  hdistinct_orbits : ∃ i j : Fin m, i ≠ j ∧
    (pVec i : ℚ) / (qVec i : ℚ) ≠ (pVec j : ℚ) / (qVec j : ℚ)
  heval_ne_zero : MvPolynomial.aeval (fun i => (pVec i : ℚ) / (qVec i : ℚ)) P ≠ 0
  denomScale : ℝ
  hdenom_ge_one : 1 ≤ denomScale
  hdenom_le_prod : denomScale ≤ ∏ i : Fin m, (qVec i : ℝ) ^ (r i)
  hinteg_lower : 1 ≤ denomScale *
    |MvPolynomial.aeval (fun i => (pVec i : ℝ) / (qVec i : ℝ)) P|
  A_lead : ℝ
  R_rem : ℝ
  hA_lead_pos : 0 < A_lead
  hR_rem_nonneg : 0 ≤ R_rem
  hrem_small : denomScale * R_rem < 1 / 2
  heval_decomp :
    |MvPolynomial.aeval (fun i => (pVec i : ℝ) / (qVec i : ℝ)) P| ≤
      A_lead *
        |γ - (pVec ⟨0, by omega⟩ : ℝ) / (qVec ⟨0, by omega⟩ : ℝ)| ^ h + R_rem
  denomExp : ℝ
  archGainExp : ℝ
  hdenom_pos : 0 < denomExp
  hgain_pos : 0 < archGainExp
  hratio_ge_two : 2 ≤ denomExp / archGainExp
  hratio_lt_three : denomExp / archGainExp < 3
  hratio_lt_base : denomExp / archGainExp < μ₀

/-- Infinite-scale Multi-Orbit Cubic Evaluation System for `(f, γ, μ₀)`:
assigns a coupled `MultiOrbitCubicDatum m γ μ₀` anchored at `(p, q)` (`pVec 0 = p`, `qVec 0 = q`)
to every close rational approximant `q ≥ q₀` with `2 * denomScale * A_lead * (c * q^(-μ))^h ≤ 1`,
mathematically forcing `c * q^(-μ) < |γ - p/q|` (`HonestIrrationalityGain γ μ₀`). -/
structure MultiOrbitCubicSystem (f : Polynomial ℤ) (γ μ₀ : ℝ) where
  hcubic : IsIrreducibleCubicRoot f γ
  q₀ : ℕ
  hq₀_pos : 1 ≤ q₀
  μ : ℝ
  c : ℝ
  hc_pos : 0 < c
  hc_le_one : c ≤ 1
  hμ_ge_two : 2 ≤ μ
  hμ_lt_base : μ < μ₀
  datumAt : ∀ (p : ℤ) (q : ℕ), q₀ ≤ q → |γ - (p : ℝ) / (q : ℝ)| ≤ 1 →
    Σ m : ℕ,
      { D : MultiOrbitCubicDatum m γ μ₀ //
        D.pVec ⟨0, by have := D.hm_ge_two; omega⟩ = p ∧
        D.qVec ⟨0, by have := D.hm_ge_two; omega⟩ = q ∧
        D.denomExp / D.archGainExp ≤ μ ∧
        2 * D.denomScale * D.A_lead * (c * (q : ℝ) ^ (-μ)) ^ D.h ≤ 1 }

/-- Soundness Theorem: every coupled `MultiOrbitCubicSystem` automatically yields an
`HonestIrrationalityGain γ μ₀` with zero unproved gap! -/
theorem multiOrbitCubicSystem_sound {f : Polynomial ℤ} {γ μ₀ : ℝ}
    (S : MultiOrbitCubicSystem f γ μ₀) :
    ∀ (p : ℤ) (q : ℕ), S.q₀ ≤ q →
      S.c * (q : ℝ) ^ (-S.μ) < |γ - (p : ℝ) / (q : ℝ)| := by
  intro p q hq
  have hq_pos_nat : 1 ≤ q := le_trans S.hq₀_pos hq
  have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos_nat
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by norm_num) hq_ge_one
  have hrpow_le_one : (q : ℝ) ^ (-S.μ) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hq_ge_one
    linarith [S.hμ_ge_two]
  have hrpow_pos : 0 < (q : ℝ) ^ (-S.μ) := Real.rpow_pos_of_pos hq_pos (-S.μ)
  have htarget_pos : 0 < S.c * (q : ℝ) ^ (-S.μ) := mul_pos S.hc_pos hrpow_pos
  have htarget_le_one : S.c * (q : ℝ) ^ (-S.μ) ≤ 1 := by
    calc
      S.c * (q : ℝ) ^ (-S.μ) ≤ 1 * 1 :=
        mul_le_mul S.hc_le_one hrpow_le_one (le_of_lt hrpow_pos) (by norm_num)
      _ = 1 := one_mul 1
  by_cases hclose : |γ - (p : ℝ) / (q : ℝ)| ≤ 1
  · obtain ⟨m, ⟨D, hp0, hq0, _hrat, hbudget⟩⟩ := S.datumAt p q hq hclose
    have hlower := D.hinteg_lower
    have hdecomp := D.heval_decomp
    rw [hp0, hq0] at hdecomp
    have hscaled :
        1 ≤ D.denomScale * D.A_lead * |γ - (p : ℝ) / (q : ℝ)| ^ D.h +
              D.denomScale * D.R_rem := by
      calc
        1 ≤ D.denomScale * |MvPolynomial.aeval (fun i => (D.pVec i : ℝ) / (D.qVec i : ℝ)) D.P| :=
          hlower
        _ ≤ D.denomScale *
              (D.A_lead * |γ - (p : ℝ) / (q : ℝ)| ^ D.h + D.R_rem) :=
          mul_le_mul_of_nonneg_left hdecomp (by linarith [D.hdenom_ge_one])
        _ = D.denomScale * D.A_lead * |γ - (p : ℝ) / (q : ℝ)| ^ D.h +
              D.denomScale * D.R_rem := by ring
    have hhalf_lt :
        (1 / 2 : ℝ) < D.denomScale * D.A_lead * |γ - (p : ℝ) / (q : ℝ)| ^ D.h := by
      linarith [D.hrem_small]
    have hDA_pos : 0 < 2 * D.denomScale * D.A_lead := by
      have hdpos : 0 < D.denomScale := lt_of_lt_of_le (by norm_num) D.hdenom_ge_one
      exact mul_pos (mul_pos (by norm_num) hdpos) D.hA_lead_pos
    have hpow_lt :
        (S.c * (q : ℝ) ^ (-S.μ)) ^ D.h < |γ - (p : ℝ) / (q : ℝ)| ^ D.h := by
      by_contra hnot
      have hle : |γ - (p : ℝ) / (q : ℝ)| ^ D.h ≤ (S.c * (q : ℝ) ^ (-S.μ)) ^ D.h :=
        le_of_not_gt hnot
      have hmul :
          2 * D.denomScale * D.A_lead * |γ - (p : ℝ) / (q : ℝ)| ^ D.h ≤ 1 := by
        calc
          2 * D.denomScale * D.A_lead * |γ - (p : ℝ) / (q : ℝ)| ^ D.h
            ≤ 2 * D.denomScale * D.A_lead * (S.c * (q : ℝ) ^ (-S.μ)) ^ D.h :=
              mul_le_mul_of_nonneg_left hle (le_of_lt hDA_pos)
          _ ≤ 1 := hbudget
      linarith
    by_contra hnot_base
    have hbase_le : |γ - (p : ℝ) / (q : ℝ)| ≤ S.c * (q : ℝ) ^ (-S.μ) :=
      le_of_not_gt hnot_base
    have hpow_le :
        |γ - (p : ℝ) / (q : ℝ)| ^ D.h ≤ (S.c * (q : ℝ) ^ (-S.μ)) ^ D.h :=
      pow_le_pow_left₀ (abs_nonneg _) hbase_le D.h
    linarith
  · exact lt_of_le_of_lt htarget_le_one (lt_of_not_ge hclose)

/-- Canonical verified projection from a `MultiOrbitCubicSystem` to `HonestIrrationalityGain`. -/
def MultiOrbitCubicSystem.toHonestGain {f : Polynomial ℤ} {γ μ₀ : ℝ}
    (S : MultiOrbitCubicSystem f γ μ₀) : HonestIrrationalityGain γ μ₀ where
  μ := S.μ
  c := S.c
  q₀ := S.q₀
  hc_pos := S.hc_pos
  hq₀_pos := S.hq₀_pos
  hμ_ge_two := S.hμ_ge_two
  hμ_lt_base := S.hμ_lt_base
  hmeasure := multiOrbitCubicSystem_sound S

/-! ## Part B. Generalized Cover / Height-Saving Mechanism Beyond Tame Conservation (`B88`) & Zero-Cover `Siegel` (`B89`) -/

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

/-- Anti-vacuity real-parameterized Cover / Height-Saving Envelope Datum:
quantifies over real cover degree `m`, source slopes `(A_src, B_src)`, target slopes `(A_tgt, B_tgt)`,
base and cover radical/discriminant pairs `(radF, discF)` and `(radK, discK)`, and heights `(hBase, hLift)`.
Explicitly prohibits:
- trivial or constant covers (`2 ≤ m`),
- degenerate zero radical (`0 < radF`),
- degenerate zero-height / root-of-unity points (`0 < hBase`, `0 < hLift`),
- violations of the `B88` radical–discriminant conservation floor (`radF + discF ≤ radK + discK`). -/
structure CoverSavingEnvelopeDatum where
  m : ℝ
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
  hdiscF_nonneg : 0 ≤ discF
  hradK_nonneg : 0 ≤ radK
  hdiscK_nonneg : 0 ≤ discK
  hhBase_pos : 0 < hBase
  hhLift_pos : 0 < hLift
  herr_nonneg : 0 ≤ err
  hA_tgt_gt_one : 1 < A_tgt
  hA_strict_saving : A_tgt < A_src
  hconservation_floor : radF + discF ≤ radK + discK
  hheight_scale : hBase ≤ m * hLift
  hsource_bound : hLift ≤ A_src * radK + B_src * discK + err
  hnet_slope_saving : m * (A_src * radK + B_src * discK) ≤ A_tgt * radF + B_tgt * discF

/-- Number-field Generalized Cover / Height-Saving Mechanism bridging a fixed-slope source bound
`AllFieldsAt A₀ B₀ C₀ E₀` to an arbitrary target radical slope `1 + 1 / (t + 1)` across all
non-degenerate number-field points (`x ≠ 0, 1`, `0 < logarithmicRadical x`, `0 < absoluteLogHeight x`),
requiring a nontrivial extension `[K : F] ≥ 2` and explicit control of both radical compression and
relative discriminant excess. -/
structure NumberFieldCoverSavingMechanism (A₀ B₀ : ℝ) (t : ℕ) where
  B_out : ℕ
  C_out : ℕ
  E_out : ℕ
  hA₀_gt_target : 1 + 1 / ((t : ℝ) + 1) < A₀
  coverWitness :
    ∀ (F : Type) [Field F] [NumberField F] (x : F),
      x ≠ 0 → x ≠ 1 →
      0 < AbcInequalityRelative.AbcStatement.logarithmicRadical x →
      0 < AbcInequalityRelative.AbcStatement.absoluteLogHeight x →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (y : K),
        2 ≤ Module.finrank F K ∧
        y ≠ 0 ∧ y ≠ 1 ∧
        (Module.finrank F K : ℝ) *
          (A₀ * AbcInequalityRelative.AbcStatement.logarithmicRadical y + B₀ * normLogDiscr K) ≤
          (1 + 1 / ((t : ℝ) + 1)) * AbcInequalityRelative.AbcStatement.logarithmicRadical x +
            (B_out : ℝ) * normLogDiscr F +
            (C_out : ℝ) * (1 + Real.log (Module.finrank ℚ F : ℝ)) ^ E_out
  impliesTargetAt :
    AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt (1 + 1 / ((t : ℝ) + 1)) B_out C_out E_out

/-- Exact gap statement between any fixed-slope `AllFieldsAt A₀ B₀ C₀ E₀` (`A₀ > 1`, e.g. `A₀ = 3^(2^420)`
from `EffectiveMordellSharp.Siegel`) and `AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit`
/ `SlopeTwoExplicit`:
1. At the real envelope level on positive radicals (`rad > 0`), any fixed `A₀ > 1 + 1/(t+1)` fails to
   dominate slope `1 + 1/(t+1)` uniformly as `rad → ∞` for every proposed additive constant `C`.
2. Bridging to `SlopeOneExplicit` (`SlopeTwoExplicit`) requires achieving `AllFieldsAt (1 + 1/(t+1)) ...`
   (`AllFieldsAt (2 + 1/(t+1)) ...`) for *every* `t : ℕ`, not merely a single fixed `A₀`. -/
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

/-! ## Locked Target Propositions for `W5-05` (`GATE_A_CONTRACTS.md`) -/

/-- Locked Target 1 (`W5-05A` — Single-Orbit Cubic Floor & Archive `EffectiveRoth` Specialization):
Every `IsSingleRationalOrbitPullback` on a degree-3 polynomial `f` obeys `3 * h ≤ ∑ i, r i * d i`,
AND `EffectiveRoth.Statement` specializes directly to `plasticCubicPoly` (`β^3 - β - 1 = 0`)
above `rothExplicitThreshold 3 n`. -/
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

/-- Locked Target 2 (`W5-05B` — Multi-Orbit Cubic Breakthrough Target):
Constructs a `MultiOrbitCubicSystem` improving the unconditional exponent on `plasticCubicPoly`
below `bugeaudGyoryPlasticBaselineExp` (or on `pureCubicPoly` below `voutierPureBaselineExp`). -/
def Target_W5_05_PlasticCubicBreakthrough : Prop :=
  ∀ β : ℝ, IsIrreducibleCubicRoot plasticCubicPoly β →
    Nonempty (MultiOrbitCubicSystem plasticCubicPoly β bugeaudGyoryPlasticBaselineExp)

def Target_W5_05_PureCubicBreakthrough : Prop :=
  ∀ α : ℝ, IsIrreducibleCubicRoot pureCubicPoly α →
    Nonempty (MultiOrbitCubicSystem pureCubicPoly α voutierPureBaselineExp)

/-- Locked Target 3 (`W5-05C` — Exact Fixed-Slope vs. `SlopeOneExplicit`/`SlopeTwoExplicit` Gap &
Symmetric-Slope Cover Obstruction under `B88` Conservation):
Proves `ExactFixedToSlopeOneGap A₀` for all `A₀ > 1`, proves `RadicalDiscriminantConservation` (`B88`),
and proves that NO `CoverSavingEnvelopeDatum` can exist whenever `A_src ≤ B_src` and `B_tgt ≤ A_tgt`
(ruling out all equal-slope cover lifts of `EffectiveMordellSharp` toward `SlopeTwoExplicit`). -/
def Target_W5_05_CoverConservationAndSlopeGap : Prop :=
  (∀ A₀ : ℝ, ExactFixedToSlopeOneGap A₀) ∧
  RadicalDiscriminantConservation ∧
  (∀ D : CoverSavingEnvelopeDatum, D.A_src ≤ D.B_src → ¬ (D.B_tgt ≤ D.A_tgt))

/-! ## Layer-2 Non-Vacuity & Falsifiability Sanity Witnesses (Compiled in Stub) -/

/-- Helper evaluation lemma: `X 0 - X 1` in `MvPolynomial (Fin 2) ℤ` is nonzero. -/
theorem auxDiffPoly_ne_zero :
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
  intro h
  have hev : MvPolynomial.eval (![1, 0] : Fin 2 → ℤ)
      (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2)) = 0 := by
    rw [h, map_zero]
  simp at hev

/-- Helper support characterization of `X 0 - X 1 : MvPolynomial (Fin 2) ℤ`. -/
private theorem auxDiffPoly_mem_support {a : Fin 2 →₀ ℕ}
    (ha : a ∈ (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) :
      MvPolynomial (Fin 2) ℤ).support) :
    a = Finsupp.single 0 1 ∨ a = Finsupp.single 1 1 := by
  have hne : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) :
      MvPolynomial (Fin 2) ℤ).coeff a ≠ 0 :=
    MvPolynomial.mem_support_iff.mp ha
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X] at hne
  by_cases h0 : Finsupp.single (0 : Fin 2) 1 = a
  · exact Or.inl h0.symm
  · by_cases h1 : Finsupp.single (1 : Fin 2) 1 = a
    · exact Or.inr h1.symm
    · simp [h0, h1] at hne

/-- Layer-2 Satisfier (`stub_satisfier_check`):
Proves that BOTH `MultiOrbitCubicDatum 2` (with `P = X₀ - X₁`, `h = 1`, distinct anchors `0/1 ≠ 1/1`,
nonzero evaluation `-1 ≠ 0`, and honest archimedean contact `|u₀ - u₁| ≤ |u₀ - γ| + |u₁ - γ|`)
AND `CoverSavingEnvelopeDatum` (when `B_src < A_src` allows radical compression traded against different
cost on `radK + discK = radF + discF > 0` with `m = 2`) are genuinely inhabited and non-vacuous! -/
theorem stub_satisfier_check :
    Nonempty (MultiOrbitCubicDatum 2 (0 : ℝ) (24321 / 10000)) ∧
    Nonempty CoverSavingEnvelopeDatum := by
  constructor
  · refine ⟨{
      hm_ge_two := by decide
      P := MvPolynomial.X 0 - MvPolynomial.X 1
      hP_ne_zero := auxDiffPoly_ne_zero
      r := fun _ => 1
      hr_pos := fun _ => by decide
      hdeg_le := by
        intro a ha i
        rcases auxDiffPoly_mem_support ha with rfl | rfl <;>
        · rw [Finsupp.single_apply]
          split_ifs <;> decide
      h := 1
      hh_pos := by decide
      hdiag_zero := by simp
      coeffL1Budget := 2
      hcoeff_budget := by
        classical
        let s0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
        let s1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
        have hs01 : s0 ≠ s1 := by
          intro h
          have hval : s0 0 = s1 0 := congrArg (fun f => f 0) h
          simp [s0, s1] at hval
        have hsub : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) :
            MvPolynomial (Fin 2) ℤ).support ⊆ ({s0, s1} : Finset (Fin 2 →₀ ℕ)) := by
          intro a ha
          rcases auxDiffPoly_mem_support ha with rfl | rfl <;> simp [s0, s1]
        calc
          ∑ a ∈ (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) :
              MvPolynomial (Fin 2) ℤ).support,
              |((MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) :
                MvPolynomial (Fin 2) ℤ).coeff a : ℝ)|
            ≤ ∑ a ∈ ({s0, s1} : Finset (Fin 2 →₀ ℕ)),
                |((MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) :
                  MvPolynomial (Fin 2) ℤ).coeff a : ℝ)| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
          _ = 2 := by
              have h01 : (Finsupp.single (0 : Fin 2) 1) ≠ (Finsupp.single (1 : Fin 2) 1) := hs01
              have h10 : (Finsupp.single (1 : Fin 2) 1) ≠ (Finsupp.single (0 : Fin 2) 1) := hs01.symm
              rw [Finset.sum_pair hs01]
              simp only [s0, s1, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, h01, h10, ↓reduceIte]
              norm_num
      C_arch := 1
      hC_arch_pos := by norm_num
      harch_contact := by
        intro u _hu
        simp only [map_sub, MvPolynomial.aeval_X, pow_one, one_mul, Fin.sum_univ_two, sub_zero]
        exact abs_sub (u 0) (u 1)
      pVec := ![1, 0]
      qVec := ![1, 1]
      hq_pos := by intro i; fin_cases i <;> decide
      hdistinct_orbits := by
        refine ⟨0, 1, by decide, ?_⟩
        norm_num
      heval_ne_zero := by simp
      denomScale := 1
      hdenom_ge_one := by norm_num
      hdenom_le_prod := by simp [Fin.prod_univ_two]
      hinteg_lower := by simp
      A_lead := 1
      R_rem := 0
      hA_lead_pos := by norm_num
      hR_rem_nonneg := by norm_num
      hrem_small := by norm_num
      heval_decomp := by simp
      denomExp := 7
      archGainExp := 3
      hdenom_pos := by norm_num
      hgain_pos := by norm_num
      hratio_ge_two := by norm_num
      hratio_lt_three := by norm_num
      hratio_lt_base := by norm_num
    }⟩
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
      hm_nontrivial := by norm_num
      hradF_pos := by norm_num
      hdiscF_nonneg := by norm_num
      hradK_nonneg := by norm_num
      hdiscK_nonneg := by norm_num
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

/-- Layer-2 Falsifier (`stub_falsifier_check`):
Proves that our anti-vacuity predicates strictly REJECT degenerate / cheating witnesses:
1. No `MultiOrbitCubicDatum` can use the zero polynomial `P = 0`, zero multiplicity `h = 0`,
   or inflated fake contact `h = 2` on `X₀ - X₁`.
2. No `CoverSavingEnvelopeDatum` can use a trivial/constant cover `m ≤ 1`, degenerate zero radical
   `radF = 0`, or symmetric source/target slopes (`A_src ≤ B_src` with `B_tgt ≤ A_tgt`, such as lifting
   `EffectiveMordellSharp` directly toward `SlopeTwoExplicit`). -/
theorem stub_falsifier_check :
    (¬ ∃ D : MultiOrbitCubicDatum 2 (0 : ℝ) (24321 / 10000), D.P = 0) ∧
    (¬ ∃ D : MultiOrbitCubicDatum 2 (0 : ℝ) (24321 / 10000), D.h = 0) ∧
    (¬ ∃ D : MultiOrbitCubicDatum 2 (0 : ℝ) (24321 / 10000),
        D.P = MvPolynomial.X 0 - MvPolynomial.X 1 ∧ D.h = 2) ∧
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.m ≤ 1) ∧
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.radF = 0) ∧
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.A_src ≤ C.B_src ∧ C.B_tgt ≤ C.A_tgt) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨D, hP⟩
    exact D.hP_ne_zero hP
  · rintro ⟨D, hh⟩
    have h1 := D.hh_pos
    omega
  · rintro ⟨D, hP, hh⟩
    let ε : ℝ := min 1 (1 / (2 * D.C_arch))
    have hCpos : 0 < D.C_arch := D.hC_arch_pos
    have hε_pos : 0 < ε := by
      dsimp [ε]
      exact lt_min (by norm_num) (div_pos (by norm_num) (by linarith))
    have hε_le_one : ε ≤ 1 := min_le_left _ _
    have hε_le_inv : ε ≤ 1 / (2 * D.C_arch) := min_le_right _ _
    let u : Fin 2 → ℝ := ![ε, 0]
    have hu_le : ∀ i : Fin 2, |u i - 0| ≤ 1 := by
      intro i
      fin_cases i
      · simp [u, abs_of_pos hε_pos, hε_le_one]
      · simp [u]
    have hbound := D.harch_contact u hu_le
    rw [hP, hh] at hbound
    simp only [u, map_sub, MvPolynomial.aeval_X, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, abs_zero, add_zero,
      abs_of_pos hε_pos] at hbound
    have hmul : D.C_arch * ε ≤ 1 / 2 := by
      have h1 : 2 * D.C_arch * ε ≤ 1 := by
        calc
          2 * D.C_arch * ε ≤ 2 * D.C_arch * (1 / (2 * D.C_arch)) :=
            mul_le_mul_of_nonneg_left hε_le_inv (by linarith)
          _ = 1 := by field_simp [ne_of_gt hCpos]
      linarith
    have hsq : D.C_arch * ε ^ 2 ≤ ε / 2 := by
      calc
        D.C_arch * ε ^ 2 = (D.C_arch * ε) * ε := by ring
        _ ≤ (1 / 2) * ε := mul_le_mul_of_nonneg_right hmul (le_of_lt hε_pos)
        _ = ε / 2 := by ring
    linarith
  · rintro ⟨C, hm⟩
    linarith [C.hm_nontrivial]
  · rintro ⟨C, hrad⟩
    linarith [C.hradF_pos]
  · rintro ⟨C, hAB_src, hBA_tgt⟩
    have hA_src_pos : 0 < C.A_src := by linarith [C.hA_tgt_gt_one, C.hA_strict_saving]
    have hm_pos : 0 < C.m := by linarith [C.hm_nontrivial]
    have hsum_K : C.A_src * (C.radK + C.discK) ≤ C.A_src * C.radK + C.B_src * C.discK := by
      nlinarith [C.hdiscK_nonneg]
    have hsum_F : C.A_src * (C.radF + C.discF) ≤ C.A_src * (C.radK + C.discK) :=
      mul_le_mul_of_nonneg_left C.hconservation_floor (le_of_lt hA_src_pos)
    have hscaled : 2 * (C.A_src * (C.radF + C.discF)) ≤
        C.m * (C.A_src * C.radK + C.B_src * C.discK) := by
      have hnonneg : 0 ≤ C.A_src * (C.radF + C.discF) :=
        mul_nonneg (le_of_lt hA_src_pos) (by linarith [C.hradF_pos, C.hdiscF_nonneg])
      calc
        2 * (C.A_src * (C.radF + C.discF))
          ≤ C.m * (C.A_src * (C.radF + C.discF)) :=
            mul_le_mul_of_nonneg_right C.hm_nontrivial hnonneg
        _ ≤ C.m * (C.A_src * C.radK + C.B_src * C.discK) :=
            mul_le_mul_of_nonneg_left (le_trans hsum_F hsum_K) (le_of_lt hm_pos)
    have hupper : C.A_tgt * C.radF + C.B_tgt * C.discF ≤ C.A_tgt * (C.radF + C.discF) := by
      nlinarith [C.hdiscF_nonneg]
    have hstrict : C.A_tgt * (C.radF + C.discF) < 2 * (C.A_src * (C.radF + C.discF)) := by
      have hsum_pos : 0 < C.radF + C.discF := by linarith [C.hradF_pos, C.hdiscF_nonneg]
      nlinarith [C.hA_strict_saving, C.hA_tgt_gt_one]
    linarith [C.hnet_slope_saving]

/-- Standard checklist aliases (`tools/spec_integrity_checklist.md` Rule 3). -/
theorem exists_nontrivial_satisfier :
    Nonempty (MultiOrbitCubicDatum 2 (0 : ℝ) (24321 / 10000)) ∧
    Nonempty CoverSavingEnvelopeDatum :=
  stub_satisfier_check

theorem exists_counterexample_without_key_hyp :
    (¬ ∃ D : MultiOrbitCubicDatum 2 (0 : ℝ) (24321 / 10000), D.P = 0) ∧
    (¬ ∃ D : MultiOrbitCubicDatum 2 (0 : ℝ) (24321 / 10000), D.h = 0) ∧
    (¬ ∃ D : MultiOrbitCubicDatum 2 (0 : ℝ) (24321 / 10000),
        D.P = MvPolynomial.X 0 - MvPolynomial.X 1 ∧ D.h = 2) ∧
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.m ≤ 1) ∧
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.radF = 0) ∧
    (¬ ∃ C : CoverSavingEnvelopeDatum, C.A_src ≤ C.B_src ∧ C.B_tgt ≤ C.A_tgt) :=
  stub_falsifier_check

end GateA_W5_05
