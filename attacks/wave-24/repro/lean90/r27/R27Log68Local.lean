import R27Log68

/-! A comparison independent of the index set of the chosen chart. -/
noncomputable section
namespace R27Log68
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500

variable {f : R} {Y : Seat59.Fixed f} {m : ℕ} {Q : R}

/-- Recover regularity from a power. The multiplier and frame may be zero. -/
theorem recoverOrder (v : Seat59.Place) (hm : 0 < m) {z : K} (h : z^m ∈ v.R) : z ∈ v.R := by
  by_cases nz : z = 0
  · rw [nz]; exact zero_mem _
  have le := ((v.regular _).mp h).resolve_left (pow_ne_zero _ nz)
  rw [v.power nz] at le
  exact (v.regular _).mpr (.inr (nonneg_of_mul_nonneg_right le (by exact_mod_cast hm)))

theorem transferOrder (v : Seat59.Place) (a : K) (hm : 0 < m) (nq : Q ≠ 0)
    (reg : inc Q * a^m ∈ v.R) {b : ℕ} {B : R}
    (base : inc B^m / inc Q^b ∈ v.R) : inc B * a^b ∈ v.R := by
  apply recoverOrder v hm
  have ne := pow_ne_zero b (Seat59.inc_ne nq)
  have h := mul_mem base (pow_mem reg b)
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ ne,← pow_mul,mul_comm m b,pow_mul,← mul_pow] at h
  exact h

/-- The common power m*b tests B against Q without a root extraction
in the base field. Only the fixed indices of D enter the forward implication. -/
theorem fixedCriterion (D : SectionOrders Y) (hd : 0 < f.totalDegree)
    (comp : Composed Y) (nr : ¬RigidPole Y)
    (hm : 0 < m) (nq : Q ≠ 0) (q : Q ∈ Y.adj.W m) (b : ℕ) (B : R) :
    (∀ i, fixedAt D i → inc B * D.a i^b ∈ (D.v i).R) ↔
      inc B^m / inc Q^b ∈ IntermediateField.adjoin ℚ {inc f} := by
  constructor
  · intro fixed
    apply horizontalConstants D hd comp nr hm nq q (b := b)
    have ne := pow_ne_zero b (Seat59.inc_ne nq)
    constructor
    · exact ⟨j f (B^m),by rw [toField_j,map_pow,div_mul_cancel₀ _ ne]⟩
    intro i _ hi
    rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ ne,← pow_mul,mul_comm m b,pow_mul,← mul_pow]
    exact pow_mem (fixed i hi) _
  intro base i hi
  exact transferOrder (D.v i) (D.a i) hm nq ((D.regular _ _).mp q i)
    (baseRegular D i (fixedOverBase D hd nr i hi) ⟨_,base⟩)

theorem horizontalCriterion (D : SectionOrders Y) (hd : 0 < f.totalDegree)
    (comp : Composed Y) (nr : ¬RigidPole Y)
    (hm : 0 < m) (nq : Q ≠ 0) (q : Q ∈ Y.adj.W m) (b : ℕ) (B : R) :
    (∀ i, overBase D i → inc B * D.a i^b ∈ (D.v i).R) ↔
      inc B^m / inc Q^b ∈ IntermediateField.adjoin ℚ {inc f} := by
  constructor
  · intro hor
    exact (fixedCriterion D hd comp nr hm nq q b B).mp
      (fun i hi => hor i (fixedOverBase D hd nr i hi))
  intro base i hi
  exact transferOrder (D.v i) (D.a i) hm nq ((D.regular _ _).mp q i)
    (baseRegular D i hi ⟨_,base⟩)

/-- Even the fixed tests of another presentation suffice, without
identifying a single chart index across the two presentations. -/
theorem independentTests (D D' : SectionOrders Y) (hd : 0 < f.totalDegree)
    (comp : Composed Y) (move : Moving Y) (b : ℕ) (B : R) :
    (∀ i, fixedAt D i → inc B * D.a i^b ∈ (D.v i).R) ↔
      ∀ i, overBase D' i → inc B * D'.a i^b ∈ (D'.v i).R := by
  obtain ⟨nr,m,Q,hm,nq,q,_,_⟩ := movingPair Y hd comp move
  exact (fixedCriterion D hd comp nr hm nq q b B).trans
    (horizontalCriterion D' hd comp nr hm nq q b B).symm

/-- With the same pair, the polynomial conclusion holds even for the
old fixed-only fit. The unguarded clearing lemma itself used all horizontals. -/
theorem fixedClearing (D : SectionOrders Y) (hd : 0 < f.totalDegree)
    (comp : Composed Y) (nr : ¬RigidPole Y) (hm : 0 < m)
    (nq : Q ≠ 0) (q : Q ∈ Y.adj.W m) (g : g0 Y * Q ∈ Y.adj.W m)
    {b : ℕ} {x : K} (fit : Fits D m Q b x) :
    ∃ (N : ℕ) (B P : R), b ≤ N ∧ B ∈ Algebra.adjoin ℚ {f} ∧ B ≠ 0 ∧
      P ∈ Y.adj.W (m*N) ∧ Q^N ∈ Y.adj.W (m*N) ∧ inc P / inc (Q^N) = inc B * x := by
  have mem := horizontalConstants D hd comp nr hm nq q fit
  apply clearLocalized D q g nq b x fit.1
  intro i hi
  exact mul_mem (baseRegular D i hi ⟨x,mem⟩) (pow_mem ((D.regular _ _).mp q i) b)

/-- Choose one denominator for all powers, functions and presentations.
The pole order is measured on the original line, before any change of indices. -/
theorem simultaneous (hd : 0 < f.totalDegree) (comp : Composed Y) (pair : PatchPair Y) :
    ∃ (m : ℕ) (Q : R), 0 < m ∧ Q ≠ 0 ∧ Q ∈ Y.adj.W m ∧ g0 Y * Q ∈ Y.adj.W m ∧
      ClearsAll Y m Q ∧ inc (g0 Y * Q) / inc Q = inc (g0 Y) ∧
      (Y.D.v Y.D.old).v (inc (g0 Y * Q) / inc Q) = -(f.totalDegree:ℤ) ∧
      ∀ D : SectionOrders Y,
        (∀ i, D.a i ≠ 0 → ∀ b : ℕ, (b : ℤ)*(-(D.v i).v (inc (g0 Y))) ≤
          (D.v i).v (inc (Q^b) * D.a i^(m*b))) ∧
        ∀ (b : ℕ) (x : K), Fits D m Q b x →
          ∃ (N : ℕ) (B P : R), b ≤ N ∧ B ∈ Algebra.adjoin ℚ {f} ∧ B ≠ 0 ∧
            P ∈ Y.adj.W (m*N) ∧ Q^N ∈ Y.adj.W (m*N) ∧ inc P / inc (Q^N) = inc B * x := by
  have move := movingOfPatches pair
  obtain ⟨m,Q,hm,nq,q,g,c,eq,all⟩ := infinity Y hd comp move
  have nr := (movingPair Y hd comp move).1
  exact ⟨m,Q,hm,nq,q,g,c,eq,by rw [eq,Y.D.degree _ Y.genuine,R27Terminal63.degreeShift],
    fun D => ⟨all D,fun _ _ => fixedClearing D hd comp nr hm nq q g⟩⟩

/-- The geometric information independent of all extension tests. -/
structure LocalMarks (P : Extension Y) (tr : Transcendental ℚ f) where
  v : Mark P → Seat59.Place
  a : Mark P → K
  norm : ∀ x, ∃ h : K, h ≠ 0 ∧ (v x).v h = 1
  center : ∀ x, O (P.q x.val) ≃+* ↥(v x).R
  base : ∀ x (c : E f),
    (center x ((P.localIso tr x.val).symm (action P x.val c))).val = c.val
  nonzero : ∀ x, a x ≠ 0
  outside : ∀ x, ∃ j, inc (MvPolynomial.X j) ∉ (v x).R

namespace LocalMarks
variable {P : Extension Y} {tr : Transcendental ℚ f} (d : LocalMarks P tr)

/-- A single section at the marks, plus only one-sided local inclusions
above fixed indices of ANY presentation. No test equality in any power. -/
def LocalTest : Prop :=
  (∃ (m : ℕ) (Q : R), 0 < m ∧ Q ≠ 0 ∧ Q ∈ Y.adj.W m ∧
    ∀ x, inc Q * d.a x ^ m ∈ (d.v x).R) ∧
  ∃ D : SectionOrders Y, ∀ i, fixedAt D i → ∃ x : Mark P,
    (d.v x).R ≤ (D.v i).R ∧ D.a i / d.a x ∈ (D.v i).R

def degree [Fintype (Mark P)] (genus : ℕ) : Prop :=
  (∑ x, poleSize (d.v x) * weight P x) ≤ f.totalDegree ∧
  (∑ x, (d.v x).v (d.a x) * (weight P x : ℤ)) =
    (2 : ℤ)*genus - 2 + ((∑ x, weight P x : ℕ) : ℤ)

/-- This implication uses no genus or degree formula. -/
theorem allTests (hd : 0 < f.totalDegree) (comp : Composed Y) (nr : ¬RigidPole Y)
    (hm : 0 < m) (nq : Q ≠ 0) (q : Q ∈ Y.adj.W m)
    (test : d.LocalTest) (b : ℕ) (B : R) :
    (∀ x, inc B * d.a x ^ b ∈ (d.v x).R) ↔
      inc B^m / inc Q^b ∈ IntermediateField.adjoin ℚ {inc f} := by
  obtain ⟨⟨l,T,hl,nt,t,r⟩,D,covers⟩ := test
  constructor
  · intro hor
    apply (fixedCriterion D hd comp nr hm nq q b B).mp
    intro i hi
    obtain ⟨x,le,frame⟩ := covers i hi
    have h := mul_mem (le (hor x)) (pow_mem frame b)
    rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ (d.nonzero x)] at h
    exact h
  intro base x
  have ht := (fixedCriterion D hd comp nr hl nt t b B).mp
    ((fixedCriterion D hd comp nr hm nq q b B).mpr base)
  let c : E f := ⟨_,ht⟩
  let u : StalkAt P x (d.v x) :=
    ⟨(P.localIso tr x.val).symm.trans (d.center x),d.base x⟩
  have reg : c.val ∈ (d.v x).R := u.base c ▸ (u.iso (action P x.val c)).property
  exact transferOrder (d.v x) (d.a x) hl nt (r x) reg

theorem matchOfLocal (hd : 0 < f.totalDegree) (comp : Composed Y) (nr : ¬RigidPole Y)
    (test : d.LocalTest) : Match P d.v d.a := by
  obtain ⟨m,Q,hm,nq,q,_⟩ := test.1
  intro b B _
  exact (d.allTests hd comp nr hm nq q test b B).trans
    (horizontalCriterion (chartOrders Y) hd comp nr hm nq q b B).symm

def boundary (hd : 0 < f.totalDegree) (comp : Composed Y) (nr : ¬RigidPole Y)
    (test : d.LocalTest) : BoundaryData P tr :=
  ⟨d.v,d.a,d.norm,d.matchOfLocal hd comp nr test,d.center,d.base,d.nonzero,d.outside⟩

end LocalMarks

/-- The geometric interface with a one-section test in the positive case. -/
def LocalComparison (P : Extension Y) (tr : Transcendental ℚ f) : Prop :=
  letI := (P.finite tr).fintype
  let s := ∑ x, weight P x
  ∃ genus : ℕ,
    (2 < 2*genus+s → PatchPair Y) ∧
    (2 < 2*genus+s → ∃ d : LocalMarks P tr, d.LocalTest ∧ d.degree genus) ∧
    (genus = 0 → ∀ x : Mark P, RationalPoint P x → (∀ y : Mark P, y = x) → RationalOpen f) ∧
    (genus = 0 → s = 2 → TwoOpen f)

theorem comparisonOfLocal (P : Extension Y) (tr : Transcendental ℚ f)
    (hd : 0 < f.totalDegree) (comp : Composed Y) (h : LocalComparison P tr) :
    Comparison P tr := by
  let _ := (P.finite tr).fintype
  obtain ⟨γ,pair,marks,one,two⟩ := h
  refine ⟨γ,pair,fun pos => ?_,one,two⟩
  obtain ⟨d,test,deg⟩ := marks pos
  have nr := (movingPair Y hd comp (movingOfPatches (pair pos))).1
  exact ⟨d.boundary hd comp nr test,deg⟩

def LocalInput (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
      Composed z.fixed → LocalComparison P (nonconstant (domainRegular f _ ns).1)

theorem inputOfLocal (tails : Tails) (h : LocalInput tails) : Input tails := by
  intro s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res bad neg comp
  exact comparisonOfLocal P (nonconstant (domainRegular f _ ns).1) (by omega) comp
    (h s t f hs hd hi hu ns arc cl gi cmp sm miss small res bad neg comp)

theorem localPayment (tails : Tails) (h : LocalInput tails) : GeometricInput tails :=
  payment tails (inputOfLocal tails h)

theorem localApplication (h : LocalInput R27Composed67.tails67)
    (trans : TransverseInput R27Composed67.tails67) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  application (inputOfLocal _ h) trans tv planes

end R27Log68
end
