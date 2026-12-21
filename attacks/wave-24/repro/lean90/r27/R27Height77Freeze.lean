import R27Rigid73Apply
import R27Exclude73Apply
import R27LogBound73Apply

/-! Degree one, over every number field. The scalar tests below exercise
the threshold and the quantifiers, not the existence of a packing polynomial. -/
noncomputable section
namespace R27Height77Freeze
open Row27 Filter
open PolynomialValues.Arithmetic.Deduction.BinaryValues
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6500

section Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial

abbrev baseField (K : Type) [Field K] := (⊥ : IntermediateField K (AlgebraicClosure K))

local instance baseNumber (k : Type) [Field k] [NumberField k] :
    NumberField (baseField k) := by
  let _ : Module.Finite ℚ (baseField k) := Module.Finite.trans k _
  exact ⟨⟩

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  (π : X ⟶ sp K) (D : X.IdealSheafData) (A : X.Modules) (M : CountingModel π)

/-- On the fixed model, with the actual support, heights and all presentations. -/
def Estimate (ε : ℝ) : Prop :=
  ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
    ∀ (h B : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h → Weil A B →
      ∃ C : ℝ, ∀ (x : AlgPt π) (P : FieldOfDefinition x),
        supp x.val ∉ Z → Module.finrank K P.F ≤ 1 →
        h x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * B x + C

/-- Only bottom-field points and literal formula values, with no choice
of height function. The exceptional set precedes both sets of metric data. -/
def FormulaTest (ε : ℝ) : Prop :=
  ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
    ∀ (m : Model π (logCanonicalBundle π D)) (b : StalkCoordinates (logCanonicalBundle π D))
      (H : Hermitian π b) (n : Model π A) (c : StalkCoordinates A) (J : Hermitian π c),
      ∃ C : ℝ, ∀ y : Pt π (baseField K), supp y.val ∉ Z →
        formula m b H y 1 ≤ normalizedLogDiscriminant K + count M D.support y +
          ε * formula n c J y 1 + C

def Grid : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    (Y : Scheme.{0}) (p : Y ⟶ sp k) [Smooth p] [IsProper p] [IsIntegral Y]
    (d : Y.IdealSheafData) (_ : HasNormalCrossings d)
    (L : Y.Modules) (_ : IsLine L) (_ : Big p L)
    (N : CountingModel p) (j : ℕ) (_ : 0 < j),
    FormulaTest p d L N (1 / (j : ℝ)) ∧ FormulaTest p d L N j

def Cofinal : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] {Y : Scheme.{0}}
    (p : Y ⟶ sp k) (d : Y.IdealSheafData) (L : Y.Modules) (N : CountingModel p)
    (δ : ℕ → ℝ), (∀ i, 0 < δ i) → (∀ ε : ℝ, 0 < ε → ∃ i, δ i ≤ ε) →
    (∀ B : AlgPt p → ℝ, Weil L B → ∃ l : ℝ, ∀ x, l ≤ B x) →
    (∀ i, Estimate p d L N (δ i)) → ∀ ε : ℝ, 0 < ε → Estimate p d L N ε
end Height

/-- The full rational prefix, before selection of a sector model. -/
def NoArc : Prop :=
  ∀ (s t : ℝ) (f : BinaryPolynomial), s < t → 2 < f.totalDegree →
    (∀ z : Plane, ∃ a : ℤ, value (liftRat f) z = (a : ℝ)) →
    ¬BddBelow (Set.range (integerEvaluation f)) →
    ¬SingleParameter (cone s t) (value (liftRat f)) → ¬ArcPair s t (liftRat f)

def SectorResults : Prop :=
  NoArc ∧ (∀ tails : R27Canonical64.Tails, R27Sector66.Frontier tails) ∧
  (∀ tails : R27Canonical64.Tails, R27Composed67.GeometricInput tails) ∧
  R27Exclude73Freeze.Exceptional

open R27Terminal63 R27Canonical64 R27Smooth62 R27Real66

/-- A statement at every later admissible meeting on the actual resolution.
It uses neither a nonnegative plane guard nor a sector hypothesis. -/
def Dichotomy : Prop :=
  ∀ (f : BinaryPolynomial) (hd : 0 < f.totalDegree)
    (z : Reached (assemble further (endGoal R27Tails67.tails67) f hd))
    (τ : Trace z.y) (m : Meeting z τ), R27Classification58.Regular f →
    ¬ (Meeting.A z τ m).big → R27Sector65.Ruled f ∨ R27Sector66.Multiplicative f

def SectorBig : Prop :=
  ∀ s t f hs hd hi hu ns arc,
    let z := select (sectorT further (endGoal R27Tails67.tails67) s t f hs hd hi hu ns arc)
    ∀ (τ : Trace z.y) (m : Meeting z τ), (Meeting.A z τ m).big

def Target : Prop :=
  (Capture ↔ TVOne) ∧ (TVSpec → TVOne) ∧ PencilArithmetic ∧
  (CoverArithmetic → TVOne → SectorResults) ∧
  Seat58.Construction ∧ (Grid ↔ TVOne) ∧ Cofinal ∧ Dichotomy ∧ SectorBig

/-- Actual assembly at degree one. All three conjuncts of the archive
statement are obtained by using the original angle and slope consumers. -/
theorem consumer (w : Target) (covers : CoverArithmetic) (tv : TVOne) :
    PolynomialValues.Statement := by
  have few := fewOfNonnegative (counts_of_outside (outside_of_pencils w.2.2.1 tv))
  have angle := angle27 excludeLow_proved (high_of_descent few (sections_of_covers covers tv))
  exact assemble27 few angle (slope27 angle quadraticSlope_proved)

theorem captured (w : Target) (covers : CoverArithmetic) (cap : Capture) :
    PolynomialValues.Statement :=
  consumer w covers (w.1.mp cap)

theorem restricted (w : Target) (covers : CoverArithmetic) (tests : Grid) :
    PolynomialValues.Statement ∧ SectorResults :=
  let tv : TVOne := w.2.2.2.2.2.1.mp tests
  ⟨consumer w covers tv,w.2.2.2.1 covers tv⟩

theorem coversOf (w : Target) : CoverArithmetic :=
  Seat58.covers w.2.2.2.2.1

theorem geometric (w : Target) (tests : Grid) :
    PolynomialValues.Statement ∧ SectorResults :=
  restricted w (coversOf w) tests

theorem oneInput (w : Target) (tv : TVOne) : PolynomialValues.Statement :=
  consumer w (coversOf w) tv

/-- The degree-two cutoff is indispensable even on a closed signed arc. -/
theorem triangleBoundary :
    let f := R27Sector66.Frozen.triangle
    let t := Real.arctan 1
    0 < t ∧ f.totalDegree = 2 ∧ ArcPair 0 t (liftRat f) ∧
      R27Sector65.PlaneCoordinate f ∧ ¬ 2 < f.totalDegree := by
  obtain ⟨hs,_,_,d,g,a⟩ := R27Sector66.Driver.legal
  exact ⟨hs,d,a,Or.inr ⟨_,g⟩,by omega⟩

/-- A real reached cubic gives big later fibres at arbitrarily late levels.
No degree-three arc is assumed. -/
theorem cubicMeeting :
    let f := Adjoint69Apply.cubic
    f.totalDegree = 3 ∧ ∃ hd : 0 < f.totalDegree,
      let z := select (assemble further (endGoal R27Tails67.tails67) f hd)
      let τ := Classical.choice (Trace.history hd z.valid)
      ∀ n : ℕ, ∃ m : Meeting z τ, n < m.r ∧ z.fixed.r < m.r ∧
        Squarefree (f - (m.r : BinaryPolynomial)) ∧ (Meeting.A z τ m).big ∧
        Nonempty (Seat58.Fibre z.y.G.base f m.r) := by
  intro f
  obtain ⟨d,hd,_,_,no⟩ := Adjoint69Apply.legal
  refine ⟨d,hd,?_⟩
  intro z τ n
  obtain ⟨m,late⟩ := meetings z τ hd n
  have big : (Meeting.A z τ m).big := by
    by_contra small
    exact no m ((R27Sector66.fixedIffSmall _ hd).mpr small)
  exact ⟨m,late,m.later,m.reduced,big,⟨(Meeting.A z τ m).fibre big⟩⟩

/-- Squarefree and later alone do not imply bigness. -/
theorem linearMeeting :
    let f : BinaryPolynomial := MvPolynomial.X 0
    let T := assemble further (endGoal R27Tails67.tails67) f Origin62.legal
    ∃ z : Reached T, ∃ τ : Trace z.y, ∃ m : Meeting z τ,
      z.fixed.r < m.r ∧ Squarefree (f - (m.r : BinaryPolynomial)) ∧
        ¬ (Meeting.A z τ m).big := by
  intro f T
  obtain ⟨z,_,_,lin,_⟩ := R27Tails67.legal67 R27Tails67.tails67
  let τ := Classical.choice (Trace.history Origin62.legal z.valid)
  let m := meet z τ Origin62.legal
  exact ⟨z,τ,m,m.later,m.reduced,fun big =>
    (growthTest z τ Origin62.legal).mp ((generalBig z τ Origin62.legal m.regular).mp big) lin⟩

/-! Two labelled rank-one fields for the quantifier test. These are
two presentations of the ground field, not two different minimal fields
of one algebraic point. The excess table is artificial. -/
def rank : Bool → ℕ
  | false => Module.finrank ℚ ℚ
  | true => Module.finrank ℚ Seat56.ground

theorem ranks :
    (∀ i, rank i = 1) ∧ Module.finrank ℚ Blowup60.QI = 2 ∧
    ¬ Module.finrank ℚ Blowup60.QI ≤ 1 := by
  refine ⟨?_,Blowup60.degreeTwo,by rw [Blowup60.degreeTwo]; decide⟩
  intro i
  cases i
  · exact Module.finrank_self ℚ
  exact Seat56.degreeOne

def cut : Set ℝ := Set.Iic 0

def bounded (x : ℝ) (i : Bool) : ℝ :=
  if x ≤ 0 then -x else if i then min x 1 else 0

def escaping (x : ℝ) (i : Bool) : ℝ := if i then x else 0

def hit (f : ℝ → Bool → ℝ) (N x : ℝ) : Prop :=
  ∃ i, rank i ≤ 1 ∧ Real.log N ≤ f x i

def absorbed (f : ℝ → Bool → ℝ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ x, hit f N x → x ∈ cut

def uniform (f : ℝ → Bool → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x, ∀ i, x ∉ cut → rank i ≤ 1 → f x i ≤ C

theorem properCut : IsClosed cut ∧ cut ≠ Set.univ ∧ (0 : ℝ) ∈ cut ∧ (1 : ℝ) ∉ cut := by
  have h : (1 : ℝ) ∉ cut := by norm_num [cut]
  exact ⟨isClosed_Iic,fun e => h (e.symm ▸ Set.mem_univ (1 : ℝ)),(le_rfl : (0:ℝ) ≤ 0),h⟩

theorem legal :
    bounded (1/2) true ≠ bounded 1 true ∧ uniform bounded ∧ absorbed bounded ∧
    ∀ N : ℝ, 1 < N → -Real.log N ∈ cut ∧ hit bounded N (-Real.log N) := by
  have ub (x : ℝ) (i : Bool) (hx : x ∉ cut) : bounded x i ≤ 1 := by
    have pos : ¬x ≤ 0 := hx
    rw [bounded,ite_eq_right pos]
    cases i
    · exact zero_le_one
    exact min_le_right _ _
  refine ⟨by norm_num [bounded, min_def],⟨1,fun x i hx _ => ub x i hx⟩,?_,?_⟩
  · filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1)] with N hn
    rintro x ⟨i,_,h⟩
    exact Classical.byContradiction fun off => hn.not_ge (h.trans (ub x i off))
  intro N hN
  have le := neg_nonpos.mpr (Real.log_pos hN).le
  exact ⟨le,true,(ranks.1 true).le,by simp [bounded,le]⟩

theorem boundary :
    1 < Real.exp 1 ∧ hit bounded (Real.exp 1) 1 ∧ (1 : ℝ) ∉ cut ∧
    ¬ (∃ i, rank i ≤ 1 ∧ Real.log (Real.exp 1) < bounded 1 i) := by
  refine ⟨Real.one_lt_exp_iff.mpr one_pos,⟨true,(ranks.1 true).le,?_⟩,properCut.2.2.2,?_⟩
  · norm_num [bounded]
  rintro ⟨i,_,h⟩
  cases i <;> norm_num [bounded] at h

theorem near :
    (∀ x, ∃ C : ℝ, ∀ i, rank i ≤ 1 → escaping x i ≤ C) ∧
    (∃ C : ℝ, ∀ x, x ∉ cut → ∃ i, rank i ≤ 1 ∧ escaping x i ≤ C) ∧
    ¬ uniform escaping ∧ ¬ absorbed escaping := by
  refine ⟨?_,⟨0,fun _ _ => ⟨false,(ranks.1 false).le,le_rfl⟩⟩,?_,?_⟩
  · intro x
    refine ⟨max 0 x,?_⟩
    intro i _
    cases i
    · exact le_max_left _ _
    exact le_max_right _ _
  · rintro ⟨C,h⟩
    obtain ⟨x,hx⟩ := exists_gt (max 0 C)
    exact (lt_of_le_of_lt (le_max_right _ _) hx).not_ge
      (h x true (not_le.mpr (lt_of_le_of_lt (le_max_left _ _) hx)) (ranks.1 true).le)
  intro h
  obtain ⟨N,hN,gt⟩ := (h.and (eventually_gt_atTop 1)).exists
  exact (Real.log_pos gt).not_ge (hN (Real.log N) ⟨true,(ranks.1 true).le,le_rfl⟩)

theorem twoFields :
    (∀ i, rank i ≤ 1) ∧ escaping 2 false ≤ 1 ∧ ¬ escaping 2 true ≤ 1 ∧
    hit escaping (Real.exp 2) 2 ∧ (2 : ℝ) ∉ cut := by
  exact ⟨fun i => (ranks.1 i).le,zero_le_one,by norm_num [escaping],
    ⟨true,(ranks.1 true).le,by simp [escaping]⟩,by norm_num [cut]⟩

theorem negativeHeight :
    (-2 : ℝ) ≤ 1 * (-2) + 0 ∧ ¬ (-2 : ℝ) ≤ 2 * (-2) + 0 ∧
    (-2 : ℝ) = 2 * (-2) + (0 - (2 - 1) * (-2)) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : ℝ, 0 ≤ x → -x ≤ δ * (-x)) ∧
    ¬ (∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → -x ≤ 2 * (-x) + C) := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_⟩
  · intro δ _ le x hx
    simpa only [one_mul] using mul_le_mul_of_nonpos_right le (neg_nonpos.mpr hx)
  rintro ⟨C,h⟩
  obtain ⟨x,hx⟩ := exists_gt (max 0 C)
  linarith [h x ((le_max_left _ _).trans hx.le),le_max_right (0:ℝ) C]

end R27Height77Freeze
end
