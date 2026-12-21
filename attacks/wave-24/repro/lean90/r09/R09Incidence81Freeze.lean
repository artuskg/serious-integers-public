import R09Cover72Apply
import R09Lattice74Apply

noncomputable section
namespace R09Incidence81
open R09 Finset
open scoped Classical

/- The exact existing endpoint, with its guard visible before the existential. -/
def Frozen : Prop :=
  ∀ (A : E) (D : ℕ), orderedBox A →
    (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * Real.sqrt (weight A) → m.divisors.card ≤ D) →
    ∃ N, NormalCover A D N

theorem exactTarget : Frozen = R09.Incidence := rfl

def pack (v : R09Cover72.Vec) : Z := ![v.1,v.2.1,v.2.2]
def unpack (z : Z) : R09Cover72.Vec := (z 0,z 1,z 2)

def Family (A : E) (D : ℕ) (N : Finset Z) : Prop :=
  NormalCover A D N ∧
  (∀ a ∈ N, R09Cover72.ranges (A 0) (A 1) (A 2) (unpack a)) ∧
  (N.card : ℝ) ≤ 108 * Real.sqrt (weight A) ∧
  (∑ a ∈ N, (sectionSize (box A) id a : ℝ)) ≤ 539 * weight A * (D : ℝ)^3 ∧
  (∑ a ∈ N, Real.sqrt (sectionSize (box A) id a)) ≤
    242 * (D : ℝ)^(3/2:ℝ) * (weight A)^(3/4:ℝ) ∧
  (4 * A 1 * A 2 < A 0 → (N.card : ℝ) ≤ 9 * A 1 * A 2 ∧
    (∑ a ∈ N, (sectionSize (box A) id a : ℝ)) ≤ 54 * weight A)

def Strong : Prop :=
  ∀ (A : E) (D : ℕ), orderedBox A →
    (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * Real.sqrt (weight A) → m.divisors.card ≤ D) →
    ∃ N, Family A D N

def Gains (L : Chart) (S : Finset Z) (b : Frame) (A : E) (N : Finset Z) : Prop :=
  ((planes L b N).card : ℝ) ≤ 15228 * Real.sqrt S.card ∧
  (∑ P ∈ planes L b N, (realCount L S P : ℝ)) ≤
    539 * weight A * (dStar S.card : ℝ)^3 ∧
  (∑ P ∈ planes L b N, Real.sqrt (realCount L S P)) ≤ 242 * cost (weight A) (dStar S.card) ∧
  (∑ P ∈ planes L b N, Real.sqrt (realCount L S P)) ≤ 410000 * cost S.card (dStar S.card)

def Joint (K : Set E) (L : Chart) (S : Finset Z) (b : Frame) (A : E) (N : Finset Z) : Prop :=
  Points K L S ∧ Transfer L S b A ∧ weight A ≤ 19683 * S.card ∧
  (∀ z n, L (liftZ z) = lin3 (liftZ n) (axes L b) ↔ n = b.integral.symm z) ∧
  Result L S b A N ∧ PlaneCosts L S b A N ∧ Family A (dStar S.card) N ∧ Gains L S b A N

def EndToEnd : Prop :=
  ∀ (K : Set E) (L : Chart) (S : Finset Z), Body K → Points K L S → Full S →
    ∃ b A N, Joint K L S b A N

def BodyEnd : Prop :=
  ∀ (K : Set E) (L : Chart), Body K → ∀ v : I → Z, (∀ i, L (liftZ (v i)) ∈ K) →
    LinearIndependent ℝ (fun i => L (liftZ (v i))) → ∃ S b A N, Joint K L S b A N

def ClosedFinal : Prop :=
  ∀ (K : Set E) (L : Chart) (S : Finset Z), Body K → Points K L S → Full S →
    ∃ b A, Transfer L S b A ∧ weight A ≤ 19683 * S.card ∧
      (∀ z n, L (liftZ z) = lin3 (liftZ n) (axes L b) ↔ n = b.integral.symm z) ∧
      ∃ N, Result L S b A N ∧ PlaneCosts L S b A N

def ClosedBody : Prop :=
  ∀ (K : Set E) (L : Chart), Body K → ∀ v : I → Z, (∀ i, L (liftZ (v i)) ∈ K) →
    LinearIndependent ℝ (fun i => L (liftZ (v i))) →
    ∃ (S : Finset Z) (b : Frame) (A : E), Points K L S ∧ Transfer L S b A ∧
      weight A ≤ 19683 * S.card ∧
      (∀ z n, L (liftZ z) = lin3 (liftZ n) (axes L b) ↔ n = b.integral.symm z) ∧
      ∃ N, Result L S b A N ∧ PlaneCosts L S b A N

/- Same inputs. The inherited geometric rival ends at the implication.
   The inherited numerical rival has the sharp constants on triples. -/
theorem rivals : R09.Final ∧
    ∀ (A : E) (D : ℕ), orderedBox A →
      (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * Real.sqrt (weight A) → m.divisors.card ≤ D) →
      ∃ F, R09Cover72.Improved (A 0) (A 1) (A 2) D F ∧
        R09Cover72.cost (R09Cover72.box (A 0) (A 1) (A 2)) F ≤
          242 * (D : ℝ)^(3/2:ℝ) * (weight A)^(3/4:ℝ) :=
  ⟨R09.application, fun A D ho hd =>
    R09Cover72.strongest (A 0) (A 1) (A 2) D ⟨ho.2.2,ho.2.1,ho.1⟩ hd⟩

theorem consumer (inc : Frozen) : ClosedBody := by
  intro K L h v hv hi
  obtain ⟨S,b,A,hp,ht,hw,inv,finish⟩ := R09.fromBody K L h v hv hi
  exact ⟨S,b,A,hp,ht,hw,inv,finish inc⟩

/- Finite interface controls. The two integral points lie in the common
   section with normal (0,1,1). The first is also a normal for the second. -/
def edge : E := ![324,9,9]
def slice (A : E) (a : Z) : Finset Z := (box A).filter fun z => dot a (id z) = 0

theorem coordinateControls :
    unpack (pack (0,9,-9)) = (0,9,-9) ∧ pack (unpack ![1,0,0]) = ![1,0,0] ∧
    unpack ![0,9,-9] = (0,9,-9) ∧ pack (1,0,0) = ![1,0,0] ∧
    R09Cover72.dot (1,0,0) (0,9,-9) = dot ![1,0,0] ![0,9,-9] ∧
    R09Cover72.dot (0,1,0) (0,9,-9) = 9 ∧ dot ![0,0,1] ![0,9,-9] = -9 := by
  norm_num [pack,unpack,R09Cover72.dot,dot,Fin.sum_univ_three]

theorem edgePositive : ∀ i, 0 ≤ edge i := by
  intro i
  fin_cases i <;> norm_num [edge]

theorem edgeControls :
    orderedBox edge ∧ edge 0 = 4 * edge 1 * edge 2 ∧
    R09Cover72.legal 324 9 9 (unpack ![1,0,0]) ∧ primitive ![1,0,0] ∧
    R09Cover72.legal 324 9 9 (unpack ![0,1,1]) ∧ primitive ![0,1,1] ∧
    ![1,0,0] ∈ slice edge ![0,1,1] ∧ ![0,9,-9] ∈ slice edge ![0,1,1] ∧
    ![0,10,-9] ∉ slice edge ![0,1,1] ∧
    ![0,9,-9] ∈ slice edge ![1,0,0] ∧ ![0,10,-9] ∉ slice edge ![1,0,0] ∧
    (0,9,-9) ∈ R09Cover72.plane (R09Cover72.box 324 9 9) (1,0,0) ∧
    (0,10,-9) ∉ R09Cover72.plane (R09Cover72.box 324 9 9) (1,0,0) := by
  have p : primitive ![1,0,0] :=
    ⟨fun e => one_ne_zero (congrFun e 0 : (1:ℤ) = 0),fun _ h => isUnit_of_dvd_one (h 0)⟩
  have q : primitive ![0,1,1] :=
    ⟨fun e => one_ne_zero (congrFun e 1 : (1:ℤ) = 0),fun _ h => isUnit_of_dvd_one (h 1)⟩
  have t : R09Cover72.cut 324 9 9 = 324 := by linarith [R09Cover72.boundary.2.2.1]
  have r : R09Cover72.legal 324 9 9 (0,1,1) := by
    refine ⟨by simp,fun k _ hk _ => R09Cover72.unit_primitive k hk (dvd_zero _) (dvd_zero _),?_⟩
    norm_num [R09Cover72.ranges,R09Cover72.inside,t]
  refine ⟨by norm_num [orderedBox,edge],by norm_num [edge],R09Cover72.boundary.2.2.2,
    p,r,q,?_,?_,?_,?_,?_,R09Cover72.satisfier.2⟩
  all_goals
    rw [slice,mem_filter,memBox edge edgePositive]
    norm_num [Fin.forall_fin_succ,edge,dot,Fin.sum_univ_three]

theorem elongatedControls :
    R09Cover72.ordered 325 9 9 ∧ ¬ R09Cover72.ranges 325 9 9 (unpack ![1,0,0]) ∧
    R09Cover72.legal 325 9 9 (unpack ![0,1,0]) ∧ primitive ![0,1,0] := by
  refine ⟨by norm_num [R09Cover72.ordered],R09Cover72.just_over.1,
    ⟨?_,?_,R09Cover72.just_over.2⟩,?_,fun _ h => isUnit_of_dvd_one (h 1)⟩
  · change (0,1,0) ≠ (0 : R09Cover72.Vec)
    simp
  · exact fun k _ hk _ => R09Cover72.unit_primitive k hk (dvd_zero _) (dvd_zero _)
  · exact fun e => one_ne_zero (congrFun e 1 : (1:ℤ) = 0)

theorem fractionalControls :
    (-9:ℤ) ∈ side (19/2) ∧ (-10:ℤ) ∉ side (19/2) ∧
    (-9:ℤ) ∈ R09Cover72.side (19/2) ∧ (-10:ℤ) ∉ R09Cover72.side (19/2) := by
  rw [memSide _ (by norm_num),memSide _ (by norm_num)]
  exact ⟨by norm_num,by norm_num,R09Cover72.fractional.2.2⟩

theorem excludedControls :
    ¬ primitive 0 ∧ ¬ R09Cover72.legal 324 9 9 0 ∧
    R09Cover72.ranges 9 9 9 (2,0,0) ∧ dot ![2,0,0] ![0,9,-9] = 0 ∧
    ¬ primitive ![2,0,0] ∧ ¬ R09Cover72.legal 9 9 9 (2,0,0) := by
  refine ⟨fun h => h.1 rfl,R09Cover72.excluded.2.2,R09Cover72.multiple.2.1,
    by norm_num [dot,Fin.sum_univ_three],?_,R09Cover72.multiple.2.2.2.2.2⟩
  intro h
  have t := h.2 2 (by intro i; fin_cases i <;> norm_num)
  norm_num [Int.isUnit_iff] at t

theorem signControls :
    let a : Z := ![1,0,0]
    primitive a ∧ primitive (-a) ∧ ({a,-a} : Finset Z).card = 2 ∧
    plane stdL stdB a = plane stdL stdB (-a) ∧ (planes stdL stdB {a,-a}).card = 1 := by
  intro a
  have e : a ≠ -a := by
    intro he
    have h := congrFun he 0
    norm_num [a] at h
  have ep : plane stdL stdB a = plane stdL stdB (-a) := by
    ext x
    simp [plane,LinearMap.mem_ker,form,Finset.sum_neg_distrib]
  refine ⟨edgeControls.2.2.2.1,⟨neg_ne_zero.mpr edgeControls.2.2.2.1.1,
    fun d hd => isUnit_of_dvd_one (dvd_neg.mp (hd 0))⟩,by simp [e],ep,?_⟩
  simp [planes,ep]

theorem planarControl :
    Body thin ∧ Points thin stdL flatGrid ∧ flatGrid.Nonempty ∧
    (∀ z ∈ flatGrid, z 2 = 0) ∧ ¬ Full flatGrid :=
  ⟨rankTwo.1,rankTwo.2.1,⟨_,rankTwo.2.2.1⟩,fun _ hz => (mem_filter.mp hz).2,rankTwo.2.2.2.2.2⟩

/- Actual simultaneous geometric premises and a guarded finite instance.
   No assertion of a separate arithmetic realization is made. -/
theorem realizedControl :
    Body cube ∧ Points cube stdL grid ∧ Full grid ∧
    (∀ i, stdL (liftZ (u i)) ∈ cube) ∧ LinearIndependent ℝ (fun i => stdL (liftZ (u i))) ∧
    orderedBox nine ∧
    (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * Real.sqrt (weight nine) → m.divisors.card ≤ dStar grid.card) ∧
    Result stdL grid stdB nine trial ∧ PlaneCosts stdL grid stdB nine trial := by
  refine ⟨cubeBody,cubePoints,fullGrid,fun i => (cubePoints _).mp (gridUnit i),
    (basisLaw stdL stdB).2.1,cubeResult.1.1.1,?_,cubeResult⟩
  intro m hm hi
  exact le_sup (f := fun n : ℕ => n.divisors.card)
    (mem_Icc.mpr ⟨hm,Nat.le_floor (hi.trans cubeResult.1.2.2.1)⟩)

end R09Incidence81
