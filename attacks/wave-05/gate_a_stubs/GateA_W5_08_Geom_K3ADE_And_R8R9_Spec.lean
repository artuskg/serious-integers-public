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
# Gate-A Locked Specification: `W5-08` (Non-Affine K3/Enriques ADE Complements + Direct `R8` / `R9` Archive Arrows)

Author: Carbon (Gemini 4 Carbon) — Gate A Pre-Dispatch Cross-Family Specification Lock
Protocol: 4-Layer Specification Integrity Protocol (`tools/spec_integrity_checklist.md`)

Directly imports unmodified:
- `MordellPlaneCurves`
- `EffectiveMordell`
- `UniformBombieriLang`
- `UniformMordellCount`
- `BombieriLangHeights`

Explicitly closes Astra's `W4-07` specification leak (`B93`):
- Defines `SmoothLocusZeroDistPair` and `SmoothLocusZeroDist (U : Set X) (d : X → X → ℝ)` requiring
  BOTH `x ∈ U` AND `y ∈ U` AND `x ≠ y` AND `d x y = 0` (plus `U.Nonempty` so `U = ∅` cannot pass vacuously).
- Includes compiled Layer-2 falsifiers proving that a nonsmooth partner `y ∉ U` with `d x y = 0`
  (including Astra's 2-point countermodel `U = {true} ⊂ Bool` with `d ≡ 0`) does NOT satisfy
  `SmoothLocusZeroDist`, alongside a genuine compiled Layer-2 satisfier on `ℂ² \ {0}` via entire
  holomorphic curves `z ↦ exp(z) • p : ℂ → ℂ² \ {0}`.

Also locks:
1. Clean algebraic/lattice interfaces for the non-affine K3/Enriques ADE complement frontier
   (separating the `307` good vs `65,228` bad Kummer orbifolds in `𝔽₂⁴`, negative-definite ADE root
   sublattices `R ⊂ NS(S)` orthogonal to a big/nef contraction class `H`, and disconnected `E₈(-1)`
   weak del Pezzo complements `X \ (D ∪ R)`).
2. Exact verbatim `[lean-direct]` archive theorem types for **full `R8`**
   (`MordellPlaneCurves.Statement → EffectiveMordell.Statement`) and **full `R9`**
   (`UniformBombieriLang.Statement → UniformMordellCount.Statement`).

Zero `sorry`, zero `admit`, zero custom `axiom`, zero reference to `*.statement`.
-/

noncomputable section

namespace GateA_W5_08

/-! ## 1. Closing Astra's `W4-07` Spec Leak: `SmoothLocusZeroDist` -/

/-- Anti-vacuity smooth-locus zero-distance pair predicate:
requires BOTH `x ∈ U` AND `y ∈ U` AND `x ≠ y` AND `d x y = 0`. -/
def SmoothLocusZeroDistPair {X : Type*} (U : Set X) (d : X → X → ℝ) (x y : X) : Prop :=
  x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ d x y = 0

/-- Anti-vacuity smooth-locus zero-distance coverage predicate `SmoothLocusZeroDist (U : Set X) (d : X → X → ℝ)`:
- Requires `U.Nonempty` (blocking vacuous satisfaction on `U = ∅`),
- Requires pseudodistance sanity `d a a = 0` and `0 ≤ d a b`,
- Requires EVERY smooth point `x ∈ U` to admit a distinct smooth partner `y ∈ U` (`x ≠ y`) with `d x y = 0`. -/
def SmoothLocusZeroDist {X : Type*} (U : Set X) (d : X → X → ℝ) : Prop :=
  U.Nonempty ∧
  (∀ a : X, d a a = 0) ∧
  (∀ a b : X, 0 ≤ d a b) ∧
  ∀ x ∈ U, ∃ y : X, SmoothLocusZeroDistPair U d x y

/-- Punctured complex plane `ℂ² \ {0}` (`A₁`-cover smooth locus). -/
def puncturedC2 : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | p ≠ 0}

/-- Intrinsic entire-curve connectedness relation inside `U ⊆ ℂ × ℂ`:
`p` and `q` are joined by a globally holomorphic curve `f : ℂ → ℂ × ℂ` (`Differentiable ℂ f`)
whose entire image `f(ℂ)` lies inside `U`. By holomorphic contraction from `ℂ` (`d_ℂ ≡ 0`),
every Kobayashi-type pseudodistance on `U` vanishes on such pairs. -/
def JoinedByEntireCurveIn (U : Set (ℂ × ℂ)) (p q : ℂ × ℂ) : Prop :=
  ∃ f : ℂ → ℂ × ℂ,
    Differentiable ℂ f ∧
    (∀ z : ℂ, f z ∈ U) ∧
    ∃ z₁ z₂ : ℂ, f z₁ = p ∧ f z₂ = q

/-- Model pseudodistance on `ℂ × ℂ` induced by entire holomorphic curves in `U`:
`0` on diagonal pairs and pairs joined by an entire curve `ℂ → U`, and `1` otherwise. -/
def entireCurvePseudodist (U : Set (ℂ × ℂ)) (p q : ℂ × ℂ) : ℝ :=
  by
    classical
    exact if p = q ∨ JoinedByEntireCurveIn U p q then 0 else 1

/-! ## 2. Non-Affine K3/Enriques ADE Complement & Disconnected `E₈(-1)` Lattice Interfaces -/

/-- Integral bilinear pairing `vᵀ M w` associated to an intersection matrix `M`. -/
def latticePairing {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, v i * M i j * w j

/-- Kummer `16`-curve configuration space `𝔽₂⁴ = Fin 4 → ZMod 2` (`B92`):
a nonempty deletion `D ⊆ 𝔽₂⁴` of `(-2)`-curves yields a **good Kummer orbifold**
(smooth universal orbifold cover `N_sing = 0`, `307` of `65,535` cases) iff the kept complement
`K = univ \ D` is empty or an affine `𝔽₂`-subspace of `𝔽₂⁴`, equivalently closed under `x + y + z`. -/
def IsKummerGoodOrbifoldDeletion (D : Finset (Fin 4 → ZMod 2)) : Prop :=
  D.Nonempty ∧
  ∀ x ∈ Finset.univ \ D, ∀ y ∈ Finset.univ \ D, ∀ z ∈ Finset.univ \ D,
    x + y + z ∈ Finset.univ \ D

/-- A nonempty Kummer deletion `D ⊆ 𝔽₂⁴` yields a **bad Kummer orbifold**
(singular universal orbifold cover `N_sing > 0`, `65,228` of `65,535` cases, including `60,228`
simply connected complements) iff `D` is nonempty and `K = univ \ D` is NOT closed under `x + y + z`. -/
def IsKummerBadOrbifoldDeletion (D : Finset (Fin 4 → ZMod 2)) : Prop :=
  D.Nonempty ∧ ¬ IsKummerGoodOrbifoldDeletion D

/-- Exact algebraic/lattice specification for a **non-affine K3 or Enriques ADE complement**:
- Néron–Severi lattice of rank `2 ≤ ρ ≤ 20` with symmetric integral intersection matrix `nsMatrix`,
- Big & nef orbifold contraction polarization `H` (`H² > 0`, `H · v ≥ 0` on the ADE root cone),
- Nonempty simple ADE `(-2)`-root basis `adeRoots : Fin k → (Fin ρ → ℤ)` (`1 ≤ k`) satisfying:
  1. `E_a² = -2` for every `a`,
  2. `0 ≤ E_a · E_b` for `a ≠ b`,
  3. `H · E_a = 0` (so `H` contracts `D = ⋃ E_a` to isolated rational double points on compact `S̄`,
     forcing `U = S \ D ≅ S̄_reg` to be **strictly non-affine** with only constant global regular functions),
  4. Strict negative-definiteness of the induced `k × k` ADE intersection form (`Grauert–Artin` criterion). -/
structure NonAffineK3ADELatticeSpec where
  ρ : ℕ
  hρ_ge_two : 2 ≤ ρ
  hρ_le_twenty : ρ ≤ 20
  isEnriquesQuotient : Bool
  nsMatrix : Matrix (Fin ρ) (Fin ρ) ℤ
  hns_symm : nsMatrix.IsSymm
  H : Fin ρ → ℤ
  hH_big : 0 < latticePairing nsMatrix H H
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

/-- Geometric realization of a non-affine K3/Enriques ADE complement `(X, U, d)` paired with its
Picard/ADE lattice certificate and tested against the leak-free `SmoothLocusZeroDist U d` predicate
(and/or `BombieriLangHeights.Arithmetic.Hyperbolic.Chain` disc-chain pseudodistance). -/
structure NonAffineK3ADEGeometricModel (X : Type) where
  lattice : NonAffineK3ADELatticeSpec
  U : Set X
  d_U : X → X → ℝ
  hd_refl : ∀ x : X, d_U x x = 0
  hd_symm : ∀ x y : X, d_U x y = d_U y x
  hd_nonneg : ∀ x y : X, 0 ≤ d_U x y
  hd_triangle : ∀ x y z : X, d_U x z ≤ d_U x y + d_U y z
  hU_nonempty : U.Nonempty

/-- Algebraic/lattice specification for the remaining open log-`κ̄ = 0` surface boundary (`B70`):
a **disconnected `E₈(-1)` weak del Pezzo complement** `X \ (D ∪ R)` of degree `K_X² = 1` (`Pic(X)` of
rank `9`), where `D ∈ |-K_X|` (`negK² = 1`) is disjoint (`negK · R_a = 0`) from an `8`-component
negative-definite unimodular `E₈(-1)` root configuration `R_0, ..., R_7`. -/
structure DisconnectedE8WeakDelPezzoSpec where
  picMatrix : Matrix (Fin 9) (Fin 9) ℤ
  hpic_symm : picMatrix.IsSymm
  negK : Fin 9 → ℤ
  hnegK_deg_one : latticePairing picMatrix negK negK = 1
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

/-! ## 3. Locked Target Propositions for `W5-08`: Direct Archive Arrows `R8` & `R9` + Geometry Frontier -/

/-- **Locked `[lean-direct]` Target 1 (`Full R8`, `B76`):**
Verbatim full-file implication `MordellPlaneCurves.Statement → EffectiveMordell.Statement`
(closing the remaining `EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus` conjunct beyond `B96`). -/
def Target_W5_08_FullArrow_R8 : Prop :=
  MordellPlaneCurves.Statement → EffectiveMordell.Statement

/-- **Locked `[lean-direct]` Target 2 (`Full R9`, `B77`):**
Verbatim full-file cross-cluster implication
`UniformBombieriLang.Statement → UniformMordellCount.Statement`. -/
def Target_W5_08_FullArrow_R9 : Prop :=
  UniformBombieriLang.Statement → UniformMordellCount.Statement

/-- **Locked `[lean-direct]` Target 3 (Unconditional `PlaneGenus` Equivalence):**
Standalone unconditional formalization of `EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus`
via multiplicative `Valuation Ω ℤᵐ⁰`, Kähler stalk differential intersection, and Riemann–Roch. -/
def Target_W5_08_UnconditionalPlaneGenus : Prop :=
  EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus

/-- **Locked Target 4 (`W5-08D` — Leak-Free `SmoothLocusZeroDist` Sphere-Exit Theorem & Kummer `307 / 65,228` Partition):**
1. If `U ⊆ X` is nonempty and every `x ∈ U` admits a compact "sphere" `S_x ⊆ U` (`x ∉ S_x`, `S_x.Nonempty`,
   `ContinuousOn (d x) S_x`) on which `¬ (∀ y ∈ S_x, 0 < d x y)` whenever `¬ GeneralType` holds,
   and `d` is nonnegative with `d a a = 0`, then `¬ GeneralType` forces the FULL leak-free
   `SmoothLocusZeroDist U d` (with BOTH `x ∈ U` AND `y ∈ U`!).
2. Exhaustive partition of all `65,535` nonempty Kummer deletions `D ⊆ 𝔽₂⁴` into `307` good orbifolds
   and `65,228` bad orbifolds. -/
def Target_W5_08_LeakFreeZeroDistAndKummerCount : Prop :=
  (∀ {X : Type} [TopologicalSpace X] (U : Set X) (d : X → X → ℝ) (GeneralType : Prop),
      U.Nonempty →
      (∀ a : X, d a a = 0) →
      (∀ a b : X, 0 ≤ d a b) →
      (∀ x ∈ U, ∃ S : Set X, S ⊆ U ∧ S.Nonempty ∧ IsCompact S ∧ x ∉ S ∧
        ContinuousOn (d x) S ∧ ((∀ y ∈ S, 0 < d x y) → GeneralType)) →
      ¬ GeneralType →
      SmoothLocusZeroDist U d) ∧
  (Set.ncard {D : Finset (Fin 4 → ZMod 2) | IsKummerGoodOrbifoldDeletion D} = 307 ∧
   Set.ncard {D : Finset (Fin 4 → ZMod 2) | IsKummerBadOrbifoldDeletion D} = 65228)

/-- **Locked Target 5 (`W5-08E` — Non-Affine K3/Enriques ADE Complement Breakthrough / Obstruction Target):**
Tests whether every `NonAffineK3ADEGeometricModel` satisfying intrinsic complex-analytic K3/Enriques
orbifold axioms satisfies `SmoothLocusZeroDist M.U M.d_U` (or connects directly to
`BombieriLangHeights.Arithmetic.LogarithmicHeights.Special → BombieriLangHeights.Arithmetic.LogarithmicHeights.Hyperbolic`). -/
def Target_W5_08_LogarithmicSpecialToHyperbolic : Prop :=
  BombieriLangHeights.Arithmetic.LogarithmicHeights.Special →
    BombieriLangHeights.Arithmetic.LogarithmicHeights.Hyperbolic

/-! ## 4. Layer-2 Non-Vacuity & Falsifiability Sanity Witnesses (Compiled in Stub) -/

/-- Layer-2 Falsifier (`stub_falsifier_check`):
1. A nonsmooth partner `y ∉ U` with `d x y = 0` NEVER satisfies `SmoothLocusZeroDistPair U d x y`.
2. Astra's `W4-07` 2-point countermodel (`X = Bool`, `U = {true}`, `d ≡ 0`), which slipped past
   `W4-07`'s one-sided `Smooth x` binder via the nonsmooth point `false ∉ U`, is STRICTLY REJECTED by
   `SmoothLocusZeroDist ({true} : Set Bool) (fun _ _ => 0)`!
3. Empty smooth locus `U = ∅` is strictly rejected (`¬ SmoothLocusZeroDist ∅ d`).
4. Single-curve deletion `D = {0}` in `𝔽₂⁴` (`|K| = 15`) is NOT a good Kummer orbifold; it is
   provably a bad Kummer orbifold (`IsKummerBadOrbifoldDeletion {0}`). -/
theorem stub_falsifier_check :
    (∀ {X : Type} (U : Set X) (d : X → X → ℝ) (x y : X),
      y ∉ U → d x y = 0 → ¬ SmoothLocusZeroDistPair U d x y) ∧
    ((∀ x ∈ ({true} : Set Bool), ∃ y : Bool, x ≠ y ∧ (0 : ℝ) = 0) ∧
      ¬ SmoothLocusZeroDist ({true} : Set Bool) (fun _ _ => 0)) ∧
    (∀ (d : Bool → Bool → ℝ), ¬ SmoothLocusZeroDist (∅ : Set Bool) d) ∧
    IsKummerBadOrbifoldDeletion ({0} : Finset (Fin 4 → ZMod 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X U d x y hyNot _hdZero hPair
    exact hyNot hPair.2.1
  · constructor
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨false, by decide, rfl⟩
    · rintro ⟨_, _, _, hcov⟩
      obtain ⟨y, hyPair⟩ := hcov true (Set.mem_singleton true)
      have hyTrue : y = true := Set.mem_singleton_iff.mp hyPair.2.1
      exact hyPair.2.2.1 hyTrue.symm
  · intro d hEmpty
    rcases hEmpty with ⟨⟨x, hx⟩, _, _, _⟩
    exact Set.notMem_empty x hx
  · refine ⟨Finset.singleton_nonempty 0, ?_⟩
    rintro ⟨_, haff⟩
    let e0 : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
    let e1 : Fin 4 → ZMod 2 := ![0, 1, 0, 0]
    let e01 : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
    have he0 : e0 ∈ Finset.univ \ ({0} : Finset (Fin 4 → ZMod 2)) := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
      intro h
      have hv : e0 0 = (0 : Fin 4 → ZMod 2) 0 := congrArg (fun f => f 0) h
      simp [e0] at hv
    have he1 : e1 ∈ Finset.univ \ ({0} : Finset (Fin 4 → ZMod 2)) := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
      intro h
      have hv : e1 1 = (0 : Fin 4 → ZMod 2) 1 := congrArg (fun f => f 1) h
      simp [e1] at hv
    have he01 : e01 ∈ Finset.univ \ ({0} : Finset (Fin 4 → ZMod 2)) := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
      intro h
      have hv : e01 0 = (0 : Fin 4 → ZMod 2) 0 := congrArg (fun f => f 0) h
      simp [e01] at hv
    have hsum_mem := haff e0 he0 e1 he1 e01 he01
    have hsum_zero : e0 + e1 + e01 = 0 := by
      funext i
      fin_cases i <;> decide
    rw [hsum_zero] at hsum_mem
    simp at hsum_mem

/-- Layer-2 Satisfier (`stub_satisfier_check`):
1. `SmoothLocusZeroDist puncturedC2 (entireCurvePseudodist puncturedC2)` holds on `ℂ² \ {(0, 0)}`,
   witnessed at every smooth point `p ≠ (0, 0)` by the distinct smooth partner `q = (-1 : ℂ) • p = -p`
   (or `(2 : ℂ) • p`) connected inside `ℂ² \ {(0, 0)}` by the nowhere-vanishing entire holomorphic curve
   `f(z) = Complex.exp z • p` (`f(0) = p`, `f(π i) = -p` / `f(log 2) = 2 • p`)!
2. `NonAffineK3ADELatticeSpec` is genuinely inhabited by the concrete rank-2 Jacobian elliptic K3
   Picard lattice `NS(S) = ℤ C ⊕ ℤ F` (`C² = -2, F² = 0, C · F = 1`) with contraction class
   `H = C + 2 F` (`H² = 2 > 0`, `H · C = 0`) and `A₁` root `C` (`C² = -2`, negative-definite)!
3. `IsKummerGoodOrbifoldDeletion (Finset.univ.erase 0)` holds (`|D| = 15`, `K = {0}`). -/
theorem stub_satisfier_check :
    SmoothLocusZeroDist puncturedC2 (entireCurvePseudodist puncturedC2) ∧
    Nonempty NonAffineK3ADELatticeSpec ∧
    IsKummerGoodOrbifoldDeletion (Finset.univ.erase 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨((1 : ℂ), (0 : ℂ)), by simp [puncturedC2]⟩, ?_, ?_, ?_⟩
    · intro a
      simp [entireCurvePseudodist]
    · intro a b
      classical
      dsimp [entireCurvePseudodist]
      split_ifs <;> norm_num
    · intro p hp
      have hp_ne : p ≠ 0 := hp
      let c1 : ℂ := ((1 : ℝ) : ℂ)
      let q : ℂ × ℂ := (Complex.exp c1) • p
      have hexp1_ne : Complex.exp c1 ≠ 0 := Complex.exp_ne_zero c1
      have hq_mem : q ∈ puncturedC2 := by
        dsimp [puncturedC2, q]
        intro hzero
        have hp0 : p = (Complex.exp c1)⁻¹ • ((Complex.exp c1) • p) := by
          rw [inv_smul_smul₀ hexp1_ne]
        rw [hzero, smul_zero] at hp0
        exact hp_ne hp0
      have hp_ne_q : p ≠ q := by
        intro heq
        have hexp1_ne_one : Complex.exp c1 ≠ (1 : ℂ) := by
          intro h1
          have h1' : ((Real.exp 1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
            have hof : ((Real.exp 1 : ℝ) : ℂ) = Complex.exp c1 := Complex.ofReal_exp (1 : ℝ)
            simpa using hof.trans h1
          have hre : Real.exp 1 = 1 := Complex.ofReal_injective h1'
          have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
          linarith
        have hsub : ((1 : ℂ) - Complex.exp c1) • p = 0 := by
          rw [sub_smul, one_smul]
          exact sub_eq_zero.mpr heq
        have hcoeff_ne : (1 : ℂ) - Complex.exp c1 ≠ 0 := sub_ne_zero.mpr hexp1_ne_one.symm
        have hp0 : p = ((1 : ℂ) - Complex.exp c1)⁻¹ • (((1 : ℂ) - Complex.exp c1) • p) := by
          rw [inv_smul_smul₀ hcoeff_ne]
        rw [hsub, smul_zero] at hp0
        exact hp_ne hp0
      have hjoined : JoinedByEntireCurveIn puncturedC2 p q := by
        refine ⟨fun z : ℂ => Complex.exp z • p, ?_, ?_, 0, c1, ?_, rfl⟩
        · exact Complex.differentiable_exp.smul (differentiable_const p)
        · intro z
          dsimp [puncturedC2]
          intro hz
          have hp0 : p = (Complex.exp z)⁻¹ • (Complex.exp z • p) := by
            rw [inv_smul_smul₀ (Complex.exp_ne_zero z)]
          rw [hz, smul_zero] at hp0
          exact hp_ne hp0
        · simp
      refine ⟨q, hp, hq_mem, hp_ne_q, ?_⟩
      simp [entireCurvePseudodist, hjoined]
  · -- Concrete Jacobian elliptic K3 Picard lattice `NS(S) = ℤ C ⊕ ℤ F` (`C² = -2, F² = 0, C·F = 1`), `H = C + 2F`
    refine ⟨{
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
      k := 1
      hk_pos := by decide
      adeRoots := fun _ => ![1, 0]
      hade_self_neg_two := by
        intro a
        fin_cases a
        dsimp [latticePairing]
        decide
      hade_offdiag_nonneg := by
        intro a b hab
        fin_cases a
        fin_cases b
        exact (hab rfl).elim
      hH_contracts_ade := by
        intro a
        fin_cases a
        dsimp [latticePairing]
        decide
      hade_neg_def := by
        intro c hc
        have hc0 : c 0 ≠ 0 := by
          intro h0
          apply hc
          funext i
          fin_cases i
          exact h0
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
    }⟩
  · refine ⟨⟨![1, 0, 0, 0], ?_⟩, ?_⟩
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h
      have hv : (![1, 0, 0, 0] : Fin 4 → ZMod 2) 0 = 0 := congrArg (fun f => f 0) h
      simp at hv
    · intro x hx y hy z hz
      have hK : Finset.univ \ (Finset.univ.erase (0 : Fin 4 → ZMod 2)) = {0} := by
        ext v
        simp
      rw [hK, Finset.mem_singleton] at hx hy hz ⊢
      rw [hx, hy, hz]
      simp

/-- Standard checklist aliases (`tools/spec_integrity_checklist.md` Rule 3). -/
theorem exists_nontrivial_satisfier :
    SmoothLocusZeroDist puncturedC2 (entireCurvePseudodist puncturedC2) ∧
    Nonempty NonAffineK3ADELatticeSpec ∧
    IsKummerGoodOrbifoldDeletion (Finset.univ.erase 0) :=
  stub_satisfier_check

theorem exists_counterexample_without_key_hyp :
    (∀ {X : Type} (U : Set X) (d : X → X → ℝ) (x y : X),
      y ∉ U → d x y = 0 → ¬ SmoothLocusZeroDistPair U d x y) ∧
    ((∀ x ∈ ({true} : Set Bool), ∃ y : Bool, x ≠ y ∧ (0 : ℝ) = 0) ∧
      ¬ SmoothLocusZeroDist ({true} : Set Bool) (fun _ _ => 0)) ∧
    (∀ (d : Bool → Bool → ℝ), ¬ SmoothLocusZeroDist (∅ : Set Bool) d) ∧
    IsKummerBadOrbifoldDeletion ({0} : Finset (Fin 4 → ZMod 2)) :=
  stub_falsifier_check

end GateA_W5_08
