import EffectiveMordell
import MordellPlaneCurves

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Offline candidate: not elaborated or kernel-checked.
open scoped WithZero

noncomputable section

namespace Wave6

open MvPolynomial

abbrev Kbar := EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers

/-- Definitional agreement of the two attached plane-curve predicates. -/
theorem largeHeight_agrees (G : MvPolynomial (Fin 2) Kbar) :
    EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight G ↔
      MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight G := Iff.rfl

/-- The literal PlaneGenus goal, expressed using the attached HasModel. -/
theorem planeGenus_iff_hasModel :
    EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus ↔
      ∀ G : MvPolynomial (Fin 2) Kbar,
        EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight G ↔
          EffectiveMordell.HasModel G := Iff.rfl

/-- Convert the two scalar coordinate bounds to the max formulation, and back. -/
theorem plane_iff_mordell :
    EffectiveMordell.Arithmetic.CurveHeights.Plane ↔
      MordellPlaneCurves.Statement := by
  constructor
  · intro h
    change MordellPlaneCurves.ExplicitBounds.CurveHeights.mordell_height_max_le
    intro δ K instField instNumberField i G H hδ hG hH x y hxy
    have hp := h (Module.finrank ℚ K) δ K i G H rfl hδ hG hH ![x, y] hxy
    exact max_le
      (by simpa [EffectiveMordell.AbcStatement.absoluteLogHeight,
        MordellPlaneCurves.AbcStatement.absoluteLogHeight] using hp (0 : Fin 2))
      (by simpa [EffectiveMordell.AbcStatement.absoluteLogHeight,
        MordellPlaneCurves.AbcStatement.absoluteLogHeight] using hp (1 : Fin 2))
  · intro h
    change MordellPlaneCurves.ExplicitBounds.CurveHeights.mordell_height_max_le at h
    intro d δ K instField instNumberField i G H hd hδ hG hH P hP j
    subst d
    have hcoords : ![P 0, P 1] = P := by
      funext a
      fin_cases a <;> rfl
    have hxy : MvPolynomial.eval ![P 0, P 1] G = 0 := by
      simpa only [hcoords] using hP
    have hm := h δ K i G H hδ hG hH (P 0) (P 1) hxy
    fin_cases j
    · exact (le_max_left _ _).trans hm
    · exact (le_max_right _ _).trans hm

/-- Exact bidirectional R8 reduction; no attached `statement` theorem is used. -/
theorem statement_iff :
    EffectiveMordell.Statement ↔
      (MordellPlaneCurves.Statement ∧
        EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus) := by
  change (EffectiveMordell.Arithmetic.CurveHeights.Plane ∧
      EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus) ↔ _
  exact and_congr plane_iff_mordell Iff.rfl

/-- This records the precise unresolved input, rather than assuming it silently. -/
theorem r8_of_planeGenus
    (hg : EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus) :
    MordellPlaneCurves.Statement → EffectiveMordell.Statement := by
  intro h
  exact statement_iff.mpr ⟨h, hg⟩

namespace DifferentialBridge

open EffectiveMordell.Arithmetic
open AlgebraicGeometry

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem formsOn_mono {A B : Set K} (hAB : A ⊆ B) :
    SmoothCurve.formsOn k A ≤ SmoothCurve.formsOn k B := by
  apply Submodule.span_mono
  rintro s ⟨c, hc, u, hu, rfl⟩
  exact ⟨c, hAB hc, u, hAB hu, rfl⟩

theorem generator_mem_formsOn {A : Set K} {c u : K}
    (hc : c ∈ A) (hu : u ∈ A) :
    c • KaehlerDifferential.D k K u ∈ SmoothCurve.formsOn k A := by
  apply Submodule.subset_span
  exact ⟨c, hc, u, hu, rfl⟩

theorem forms_le_local (C : SmoothCurve k) (p : C.X) :
    C.forms ≤ SmoothCurve.formsOn k (SmoothCurve.localRing p) := by
  exact iInf_le _ p

theorem mem_forms_iff (C : SmoothCurve k) (ω : Ω[C.field⁄k]) :
    ω ∈ C.forms ↔
      ∀ p : C.X, ω ∈ SmoothCurve.formsOn k (SmoothCurve.localRing p) := by
  simp only [SmoothCurve.forms, Submodule.mem_iInf]

/-- A purely exact range criterion. Establishing it at the generic point still
    requires the scheme/function-field stalk bridge. -/
theorem localRing_eq_top_iff (C : SmoothCurve k) (p : C.X) :
    SmoothCurve.localRing p = ⊤ ↔
      Function.Surjective (algebraMap (C.X.presheaf.stalk p) C.field) := by
  constructor
  · intro h z
    have hz : z ∈ SmoothCurve.localRing p := by
      rw [h]
      trivial
    exact hz
  · intro h
    apply top_unique
    intro z hz
    exact h z

end DifferentialBridge

namespace ValuationBridge

open EffectiveMordell.Arithmetic.PlaneModel
open scoped WithZero

variable (Ω : Type) [Field Ω] [Algebra Kbar Ω]

/-- The normalization in the attached Place is part of its literal data. -/
theorem place_surjective (v : Place Ω) : Function.Surjective v.1 := v.2.1

theorem place_trivial_on_constants (v : Place Ω) (a : Kbar) (ha : a ≠ 0) :
    v.1 (algebraMap Kbar Ω a) = 1 := v.2.2 a ha

/-- Constants preserve the literal pole inequalities defining the RR space. -/
theorem poleBound_smul (D : Place Ω →₀ ℤ) (a : Kbar) (f : Ω)
    (hf : ∀ v : Place Ω, v.1 f ≤ WithZero.exp (D v)) :
    ∀ v : Place Ω, v.1 (a • f) ≤ WithZero.exp (D v) := by
  intro v
  by_cases ha : a = 0
  · subst a
    simp only [zero_smul, map_zero]
    exact bot_le
  · rw [Algebra.smul_def, map_mul, v.2.2 a ha, one_mul]
    exact hf v

/-- Nonempty normalized places imply unbounded divisor degree. -/
theorem exists_divisor_degree (v : Place Ω) (n : ℤ) :
    ∃ D : Place Ω →₀ ℤ, D.degree = n := by
  classical
  refine ⟨Finsupp.single v n, ?_⟩
  change ∑ i ∈ (Finsupp.single v n).support, Finsupp.single v n i = n
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Finsupp.support_single v hn]; simp

/-- Uniqueness of the genus in the exact attached valuation definition. -/
theorem genus_unique (v : Place Ω) {g h : ℕ}
    (hg : Genus Ω g) (hh : Genus Ω h) : g = h := by
  rcases hg with ⟨N, hN⟩
  rcases hh with ⟨M, hM⟩
  rcases exists_divisor_degree Ω v (max N M) with ⟨D, hD⟩
  have hND : N ≤ D.degree := by rw [hD]; exact le_max_left _ _
  have hMD : M ≤ D.degree := by rw [hD]; exact le_max_right _ _
  have hNg := hN D hND
  have hMh := hM D hMD
  omega

/-- For arbitrary fields the valuation-genus definition can be vacuous.
    The plane-model transcendence and finite-generation conditions are needed
    to rule this case out. -/
theorem genus_of_no_places [IsEmpty (Place Ω)] (g : ℕ) : Genus Ω g := by
  refine ⟨1, ?_⟩
  intro D hD
  have hz : D = 0 := by
    ext v
    exact isEmptyElim v
  subst D
  simp [Finsupp.degree] at hD

/-- Concrete warning: the constants field itself has no normalized Place. -/
theorem no_place_constants : IsEmpty (Place Kbar) := by
  refine ⟨fun v => ?_⟩
  have he0 : (WithZero.exp (1 : ℤ) : ℤᵐ⁰) ≠ 0 := by decide
  have he1 : (WithZero.exp (1 : ℤ) : ℤᵐ⁰) ≠ 1 := by decide
  rcases v.2.1 (WithZero.exp (1 : ℤ)) with ⟨a, ha⟩
  by_cases hz : a = 0
  · exact he0 (ha.symm.trans (by simp [hz]))
  · have hv : v.1 a = 1 := by simpa using v.2.2 a hz
    exact he1 (ha.symm.trans hv)

/-- This is not a counterexample to PlaneGenus: its transcendental coordinate
    cannot lie in Kbar itself. -/
theorem genus_constants_every_nat (g : ℕ) : Genus Kbar g := by
  let : IsEmpty (Place Kbar) := no_place_constants
  exact genus_of_no_places Kbar g

end ValuationBridge

namespace PlaneEquations

open MvPolynomial

def cuspQuartic : MvPolynomial (Fin 2) Kbar := X 1 ^ 3 - X 0 ^ 4

def fermatQuartic : MvPolynomial (Fin 2) Kbar := X 0 ^ 4 + X 1 ^ 4 - 1

/-- An equation-level singular control; this does not assert a formal genus. -/
theorem cusp_parametrization {K : Type} [Field K] [Algebra Kbar K] (t : K) :
    aeval ![t ^ 3, t ^ 4] cuspQuartic = 0 := by
  simp [cuspQuartic]; ring

theorem cusp_parameter_recovery {K : Type} [Field K] (t : K) (ht : t ≠ 0) :
    t ^ 4 / t ^ 3 = t := by
  field_simp [ht]

/-- A point on the exact smooth quartic equation, not a genus computation. -/
theorem fermat_point : aeval ![(1 : Kbar), 0] fermatQuartic = 0 := by
  simp [fermatQuartic]

end PlaneEquations

end Wave6

namespace Wave6ConcreteLattice

/-- The standard integral form on the actual K3-lattice summand U^3. -/
def U3Pair (v w : Fin 6 → ℤ) : ℤ :=
  v 0 * w 1 + v 1 * w 0 + v 2 * w 3 + v 3 * w 2 +
    v 4 * w 5 + v 5 * w 4

theorem U3_even (v : Fin 6 → ℤ) : 2 ∣ U3Pair v v := by
  refine ⟨v 0 * v 1 + v 2 * v 3 + v 4 * v 5, ?_⟩
  dsimp [U3Pair]
  ring

def a1 : Fin 6 → ℤ := ![1, -1, 1, 0, 0, 0]
def a2 : Fin 6 → ℤ := ![0, 0, -1, 1, 0, 0]
def a3 : Fin 6 → ℤ := ![0, 0, 1, 0, -1, 1]
def H : Fin 6 → ℤ := ![1, 1, 0, 0, 0, 0]

theorem negative_A3_gram :
    U3Pair a1 a1 = -2 ∧ U3Pair a2 a2 = -2 ∧ U3Pair a3 a3 = -2 ∧
    U3Pair a1 a2 = 1 ∧ U3Pair a2 a3 = 1 ∧ U3Pair a1 a3 = 0 := by
  norm_num [U3Pair, a1, a2, a3]

theorem polarization_data :
    U3Pair H H = 2 ∧ U3Pair H a1 = 0 ∧ U3Pair H a2 = 0 ∧
    U3Pair H a3 = 0 := by
  norm_num [U3Pair, H, a1, a2, a3]

/-- A concrete square-minus-two lattice vector, not an assertion of effectivity. -/
def C : Fin 6 → ℤ := fun i => H i - a1 i - 2 * a2 i - a3 i

theorem curve_vector_data :
    U3Pair C C = -2 ∧ U3Pair C a1 = 0 ∧ U3Pair C a2 = 2 ∧
    U3Pair C a3 = 0 ∧ U3Pair H C = 2 := by
  norm_num [U3Pair, C, H, a1, a2, a3]

/-- The integral Gram form of <2> orthogonal-sum A3(-1). This is the
    explicit sublattice embedded below, not an abstract replacement for a K3. -/
def NS4Pair (v w : Fin 4 → ℤ) : ℤ :=
  2 * v 0 * w 0 - 2 * (v 1 * w 1 + v 2 * w 2 + v 3 * w 3) +
    v 1 * w 2 + v 2 * w 1 + v 2 * w 3 + v 3 * w 2

def intoU3 (v : Fin 4 → ℤ) : Fin 6 → ℤ := fun i =>
  v 0 * H i + v 1 * a1 i + v 2 * a2 i + v 3 * a3 i

theorem embedding_preserves_pairing (v w : Fin 4 → ℤ) :
    U3Pair (intoU3 v) (intoU3 w) = NS4Pair v w := by
  norm_num [U3Pair, intoU3, H, a1, a2, a3, NS4Pair]; ring

/-- An integral retraction proves the displayed embedding is primitive. -/
def projectNS4 (z : Fin 6 → ℤ) : Fin 4 → ℤ :=
  ![z 0 - z 2 - z 3 + z 5, z 2 + z 3 - z 5, z 3, z 5]

theorem integral_left_inverse (v : Fin 4 → ℤ) :
    projectNS4 (intoU3 v) = v := by
  funext i
  fin_cases i <;> norm_num [projectNS4, intoU3, H, a1, a2, a3] <;> ring

theorem intoU3_injective : Function.Injective intoU3 :=
  Function.LeftInverse.injective integral_left_inverse

theorem NS4_even (v : Fin 4 → ℤ) : 2 ∣ NS4Pair v v := by
  refine ⟨v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 +
    v 1 * v 2 + v 2 * v 3, ?_⟩
  dsimp [NS4Pair]
  ring

def e1 : Fin 4 → ℤ := ![0, 1, 0, 0]
def e2 : Fin 4 → ℤ := ![0, 0, 1, 0]
def e3 : Fin 4 → ℤ := ![0, 0, 0, 1]

theorem orthogonal_roots_iff (v : Fin 4 → ℤ) :
    (NS4Pair v e1 = 0 ∧ NS4Pair v e2 = 0 ∧ NS4Pair v e3 = 0) ↔
      (v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    norm_num [NS4Pair, e1, e2, e3] at h1 h2 h3
    omega
  · rintro ⟨h1, h2, h3⟩
    simp [NS4Pair, e1, e2, e3, h1, h2, h3]

/-- Arithmetic adjunction bounds for integral positive multiples of this
    primitive polarization. No geometric-genus claim is made. -/
theorem disjoint_square_and_arithmetic_genus (v : Fin 4 → ℤ)
    (hp : 1 ≤ v 0)
    (horth : NS4Pair v e1 = 0 ∧ NS4Pair v e2 = 0 ∧ NS4Pair v e3 = 0) :
    2 ≤ NS4Pair v v ∧ 2 ≤ 1 + NS4Pair v v / 2 := by
  rcases (orthogonal_roots_iff v).mp horth with ⟨h1, h2, h3⟩
  have hs : NS4Pair v v = 2 * (v 0) ^ 2 := by
    simp [NS4Pair, h1, h2, h3]; ring
  have hb : 2 ≤ NS4Pair v v := by
    rw [hs]
    nlinarith [sq_nonneg (v 0 - 1)]
  constructor
  · exact hb
  · omega

/-- Explicit vectors in the positive orthogonal complement. -/
def t1 : Fin 6 → ℤ := ![1, -1, 2, 2, -1, 1]
def t2 : Fin 6 → ℤ := ![0, 0, 0, 0, 1, 1]

theorem complement_gram :
    U3Pair t1 t1 = 4 ∧ U3Pair t2 t2 = 2 ∧ U3Pair t1 t2 = 0 ∧
    U3Pair t1 H = 0 ∧ U3Pair t2 H = 0 ∧
    U3Pair t1 a1 = 0 ∧ U3Pair t1 a2 = 0 ∧ U3Pair t1 a3 = 0 ∧
    U3Pair t2 a1 = 0 ∧ U3Pair t2 a2 = 0 ∧ U3Pair t2 a3 = 0 := by
  norm_num [U3Pair, t1, t2, H, a1, a2, a3]

/-- Positive E8 Cartan form, with central vertex 0 and arms of lengths 1,2,4. -/
def E8Pair (v w : Fin 8 → ℤ) : ℤ :=
  2 * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 +
    v 4 * w 4 + v 5 * w 5 + v 6 * w 6 + v 7 * w 7) -
  (v 0 * w 1 + v 1 * w 0 + v 0 * w 2 + v 2 * w 0 +
    v 2 * w 3 + v 3 * w 2 + v 0 * w 4 + v 4 * w 0 +
    v 4 * w 5 + v 5 * w 4 + v 5 * w 6 + v 6 * w 5 +
    v 6 * w 7 + v 7 * w 6)

theorem E8_even (v : Fin 8 → ℤ) : 2 ∣ E8Pair v v := by
  refine ⟨v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 +
    v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 -
    (v 0 * v 1 + v 0 * v 2 + v 2 * v 3 + v 0 * v 4 +
      v 4 * v 5 + v 5 * v 6 + v 6 * v 7), ?_⟩
  dsimp [E8Pair]
  ring

def E8root (i : Fin 8) : Fin 8 → ℤ := fun j => if j = i then 1 else 0

theorem E8_nondegenerate (v : Fin 8 → ℤ)
    (h : ∀ i : Fin 8, E8Pair v (E8root i) = 0) : v = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  norm_num [E8Pair, E8root] at h0 h1 h2 h3 h4 h5 h6 h7
  funext i
  change v i = 0
  fin_cases i <;> dsimp <;> omega

@[simp] theorem E8Pair_zero_right (v : Fin 8 → ℤ) : E8Pair v 0 = 0 := by
  simp [E8Pair]

@[simp] theorem NS4Pair_zero_right (v : Fin 4 → ℤ) : NS4Pair v 0 = 0 := by
  simp [NS4Pair]

/-- The concrete full rank-20 lattice 2E8(-1) orthogonal-sum <2> orthogonal-sum
    A3(-1), embedded in 2E8(-1) orthogonal-sum U^3 by the displayed integral map. -/
abbrev NS20 := (Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 4 → ℤ)

def NS20Pair (v w : NS20) : ℤ :=
  -E8Pair v.1 w.1 - E8Pair v.2.1 w.2.1 + NS4Pair v.2.2 w.2.2

def NS20H : NS20 := (0, 0, ![1, 0, 0, 0])

theorem NS20_H_degree (v : NS20) : NS20Pair NS20H v = 2 * v.2.2 0 := by
  simp [NS20Pair, NS20H, E8Pair, NS4Pair]

theorem positive_H_degree_iff (v : NS20) :
    0 < NS20Pair NS20H v ↔ 1 ≤ v.2.2 0 := by
  rw [NS20_H_degree]
  omega

theorem NS20_even (v : NS20) : 2 ∣ NS20Pair v v := by
  rcases E8_even v.1 with ⟨a, ha⟩
  rcases E8_even v.2.1 with ⟨b, hb⟩
  rcases NS4_even v.2.2 with ⟨c, hc⟩
  refine ⟨-a - b + c, ?_⟩
  dsimp [NS20Pair]
  rw [ha, hb, hc]
  ring

def Orthogonal19 (v : NS20) : Prop :=
  (∀ i : Fin 8, NS20Pair v (E8root i, 0, 0) = 0) ∧
  (∀ i : Fin 8, NS20Pair v (0, E8root i, 0) = 0) ∧
  NS20Pair v (0, 0, e1) = 0 ∧ NS20Pair v (0, 0, e2) = 0 ∧
  NS20Pair v (0, 0, e3) = 0

theorem full_root_orthogonal_iff (v : NS20) : Orthogonal19 v ↔
    v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 1 = 0 ∧ v.2.2 2 = 0 ∧ v.2.2 3 = 0 := by
  constructor
  · rintro ⟨ha, hb, h1, h2, h3⟩
    have hA : v.1 = 0 := E8_nondegenerate v.1 (by
      intro i
      simpa [NS20Pair] using ha i)
    have hB : v.2.1 = 0 := E8_nondegenerate v.2.1 (by
      intro i
      simpa [NS20Pair] using hb i)
    have hC := (orthogonal_roots_iff v.2.2).mp
      ⟨by simpa [NS20Pair] using h1, by simpa [NS20Pair] using h2,
        by simpa [NS20Pair] using h3⟩
    exact ⟨hA, hB, hC⟩
  · rintro ⟨ha, hb, h1, h2, h3⟩
    simp [Orthogonal19, NS20Pair, E8Pair, NS4Pair, e1, e2, e3,
      ha, hb, h1, h2, h3]

theorem full_disjoint_square_and_arithmetic_genus (v : NS20)
    (hp : 1 ≤ v.2.2 0) (horth : Orthogonal19 v) :
    2 ≤ NS20Pair v v ∧ 2 ≤ 1 + NS20Pair v v / 2 := by
  rcases (full_root_orthogonal_iff v).mp horth with ⟨ha, hb, h1, h2, h3⟩
  have hs : NS20Pair v v = NS4Pair v.2.2 v.2.2 := by
    simp [NS20Pair, E8Pair, ha, hb]
  have hc := disjoint_square_and_arithmetic_genus v.2.2 hp
    ((orthogonal_roots_iff v.2.2).mpr ⟨h1, h2, h3⟩)
  simpa only [hs] using hc

end Wave6ConcreteLattice

namespace Wave6Equations

def positiveSextic {R : Type} [CommRing R] (x y z : R) : R :=
  y ^ 3 * z ^ 3 - 5 * x ^ 2 * y ^ 2 * z ^ 2 + 15 * x ^ 4 * y * z -
    8 * x ^ 5 * (y + z) + 5 * x ^ 6

def sixLine {R : Type} [CommRing R] (x y z : R) : R :=
  x * y * z * (x - y) * (y - z) * (z - x)

theorem positive_diagonal {R : Type} [CommRing R] (x y : R) :
    positiveSextic x y y = (x - y) ^ 4 * (5 * x ^ 2 + 4 * x * y + y ^ 2) := by
  dsimp [positiveSextic]
  ring

theorem positive_y_zero {R : Type} [CommRing R] (x z : R) :
    positiveSextic x 0 z = x ^ 5 * (5 * x - 8 * z) := by
  dsimp [positiveSextic]
  ring

theorem explicit_affine_entire_equation (t : ℂ) :
    positiveSextic 1 0 ((5 - t ^ 2) / 8) = t ^ 2 := by
  norm_num [positiveSextic]; ring

theorem diagonal_conic_parametrization {R : Type} [CommRing R] (r s : R) :
    (r ^ 2 + s ^ 2) ^ 2 =
      5 * (2 * r * s) ^ 2 +
      4 * (2 * r * s) * (r ^ 2 - 4 * r * s - s ^ 2) +
      (r ^ 2 - 4 * r * s - s ^ 2) ^ 2 := by
  ring

theorem elliptic_family_pullback {R : Type} [CommRing R] (l t : R) :
    sixLine ((l * t + 1) ^ 2) ((t + l) ^ 2) (4 * l * t) =
      -4 * l * (l ^ 2 - 1) * (t ^ 3 - t) *
        ((l * t + 1) * (t + l) * (t - l) * (l * t - 1)) ^ 2 := by
  dsimp [sixLine]
  ring

def orb19A1 : ℚ := 24 - 19 * (2 - 1 / 2)
def orb2E8A3 : ℚ := 24 - 2 * (9 - 1 / 120) - (4 - 1 / 4)
def orb4D4A1 : ℚ := 24 - 4 * (5 - 1 / 8) - 3 * (2 - 1 / 2)

theorem nineteen_nodes_negative : orb19A1 = -9 / 2 ∧ orb19A1 < 0 := by
  norm_num [orb19A1]

theorem nineteen_nodes_excluded_by_BMY (h : 0 ≤ orb19A1) : False := by
  norm_num [orb19A1] at h

theorem two_E8_A3_positive : orb2E8A3 = 34 / 15 ∧ 0 < orb2E8A3 := by
  norm_num [orb2E8A3]

theorem four_D4_three_A1_zero : orb4D4A1 = 0 := by
  norm_num [orb4D4A1]

theorem severi_expected_dimension (k m g : ℤ) :
    (1 + k * m ^ 2) - (1 + k * m ^ 2 - g) = g := by
  ring

end Wave6Equations

end

#print axioms Wave6.statement_iff
#print axioms Wave6.ValuationBridge.genus_unique
#print axioms Wave6.ValuationBridge.genus_constants_every_nat
#print axioms Wave6ConcreteLattice.NS20_even
#print axioms Wave6ConcreteLattice.full_root_orthogonal_iff
#print axioms Wave6ConcreteLattice.full_disjoint_square_and_arithmetic_genus
#print axioms Wave6Equations.explicit_affine_entire_equation
#print axioms Wave6Equations.elliptic_family_pullback
