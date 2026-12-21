import R31Apart76Apply

/-! Signed target and comparison. Conditional use of the three provisional T76 modules.
The controls below are algebraic, with no inference of arithmetic reachability. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Boundary80.Freeze
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Arrangement68 R31Tail69
open R31Bridge71 (Label initial)
open R31Refine70 (Ray Cover)
open R31Frames72.Apply (SquareCase)
open R31Image68 (OnRoots)
open R31Apart76 (SingleShift)
open R31Apart76.Retained (Seeded RowsTest)
open scoped Classical

def Target : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      let q := ask a
      ¬ SquareCase r.α q → ¬ SingleShift r.α q →
      ∃ L, splitList r.α q L ∧
      ∃ (F : Type) (_ : Field F) (t : RingP r.K →+* F), RingHom.ker t = ideal r.α [torusEq q] ∧
      ∃ (M : Ray → Label r.K q) (E : Cover) (T : List (Rows r.K q)),
        let B := initial q L ++ T
        Seeded q L M E B r.α ∧ RowsTest q L B t

theorem locked : Target = R31Apart76.Boundary := rfl

theorem apart (h : Target) : R31Frames72.Apply.Apart :=
  R31Apart76.reduction.mp (R31Apart76.sufficient (locked.mp h))

theorem supply (h : Target) : R31Tail69.Supply :=
  R31Apart76.Apply.supply (R31Apart76.sufficient (locked.mp h))

def Consumer : Prop :=
  Target → OnRoots @R31Roots72.Apply.Remaining → R31Children72.Residual →
    R31Seven70.Guarded @R31Supply72.Apply.Pivots → solveSpec →
    R31Tail69.Supply ∧ R31Resolve71.Freeze.Result

theorem consume (h : Target) (r : OnRoots @R31Roots72.Apply.Remaining)
    (c : R31Children72.Residual) (g : R31Seven70.Guarded @R31Supply72.Apply.Pivots)
    (s : solveSpec) : R31Tail69.Supply ∧ R31Resolve71.Freeze.Result :=
  R31Apart76.Apply.combined (R31Apart76.sufficient (locked.mp h)) r c g s

theorem endpoint : Consumer := consume

/-- Same guarded requests. Direct Residual bypasses the history and suffices for Apart.
The reverse implication to Target is deliberately absent. -/
theorem comparison :
    (Target → R31Apart76.Residual) ∧
    (R31Apart76.Residual ↔ R31Frames72.Apply.Apart) ∧
    (R31Tail69.Supply ↔ R31Apart76.Residual) :=
  ⟨fun h => R31Apart76.sufficient (locked.mp h), R31Apart76.reduction,
    R31Apart76.Apply.exactResidual⟩

namespace Controls
open R31Histories70 (Crosses affineParameters)
open R31Resolve71 (openCrosses OpenImage)

abbrev Plane := MvPolynomial (Fin 2) ℚ
def x : Plane := X 0
def y : Plane := X 1
def point (a b : ℚ) : Plane →+* ℚ := MvPolynomial.eval ![a,b]
def kill (i : Fin 2) : Plane →+* Plane :=
  (aeval (R := ℚ) fun j => if j = i then (0 : Plane) else X j).toRingHom
def axis (i : Fin 2) := RingHom.ker (kill i)
def junction := RingHom.ker (point 0 0)

theorem pointX (a b : ℚ) : point a b x = a := by simp [point,x]
theorem pointY (a b : ℚ) : point a b y = b := by simp [point,y]
theorem closed (a b : ℚ) : (RingHom.ker (point a b)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨C c,by simp [point]⟩)

theorem through (i : Fin 2) : axis i ≤ junction := by
  have law : (point 0 0).comp (kill i) = point 0 0 := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [point,kill]
    intro j
    fin_cases j <;> fin_cases i <;> simp [point,kill]
  intro p hp
  apply RingHom.mem_ker.mpr
  rw [← law,RingHom.comp_apply,RingHom.mem_ker.mp hp,map_zero]

/-- a/b is represented by a numerator and a denominator away from P. -/
def ratio (P : Ideal Plane) (a b : Plane) :=
  ∃ u v : Plane, u ∉ P ∧ a*u = b*v

theorem reciprocal (P : Ideal Plane) (a : Plane) : ¬ ratio P 1 a ↔ a ∈ P := by
  constructor
  · intro h
    by_contra e
    exact h ⟨a,1,e,by ring⟩
  rintro ha ⟨u,v,hu,e⟩
  rw [one_mul] at e
  exact hu (e.symm ▸ P.mul_mem_right v ha)

def loss (P : Ideal Plane) := ¬ ratio P 1 x ∨ ¬ ratio P 1 y

theorem support (P : Ideal Plane) [p : P.IsPrime] : loss P ↔ x*y ∈ P := by
  rw [loss,reciprocal,reciprocal,p.mul_mem_iff_mem_or_mem]

theorem generic :
    (⊥ : Ideal Plane).IsPrime ∧ ¬ loss ⊥ := by
  refine ⟨inferInstance,?_⟩
  rw [support,Ideal.mem_bot]
  exact mul_ne_zero (X_ne_zero _) (X_ne_zero _)

theorem onAxis :
    (axis 0).IsPrime ∧ axis 0 < junction ∧ ¬ ratio (axis 0) 1 x ∧
      ratio (axis 0) x 1 ∧ ratio (axis 0) 1 y := by
  have pr : (axis 0).IsPrime := RingHom.ker_isPrime _
  have hy : y ∉ axis 0 := by simp [y,axis,RingHom.mem_ker,kill,X_ne_zero]
  refine ⟨pr,lt_of_le_not_ge (through _) (fun e => hy (e (RingHom.mem_ker.mpr
    (pointY 0 0)))),(reciprocal _ _).mpr ?_,⟨1,x,pr.one_notMem,by ring⟩,⟨y,1,hy,by ring⟩⟩
  simp [axis,x,RingHom.mem_ker,kill]

theorem crossing :
    junction.IsMaximal ∧ ¬ ratio junction 1 x ∧ ¬ ratio junction 1 y :=
  ⟨closed _ _,(reciprocal _ _).mpr (RingHom.mem_ker.mpr (pointX _ _)),
    (reciprocal _ _).mpr (RingHom.mem_ker.mpr (pointY _ _))⟩

theorem lowerPrime :
    (x ∈ junction ↔ x*y ∈ junction) ∧
      ∃ P : Ideal Plane, P.IsPrime ∧ P < junction ∧ x ∉ P ∧ x*y ∈ P := by
  have hx : x ∈ junction := RingHom.mem_ker.mpr (pointX 0 0)
  have out : x ∉ axis 1 := by simp [x,axis,RingHom.mem_ker,kill,X_ne_zero]
  refine ⟨iff_of_true hx (junction.mul_mem_right y hx),axis 1,RingHom.ker_isPrime _,
    lt_of_le_not_ge (through _) (fun e => out (e hx)),out,(axis 1).mul_mem_left x ?_⟩
  simp [axis,y,RingHom.mem_ker,kill]

def rowAt (i : Fin 2) : Plane →+* ℚ := if i = 0 then point 0 1 else point 1 0
def optionAt (j : Fin 2) : Plane := if j = 0 then x else y

theorem twoRows :
    (∀ i, ∃ j, IsUnit (rowAt i (optionAt j))) ∧
    ¬ ∃ j, ∀ i, IsUnit (rowAt i (optionAt j)) := by
  constructor
  · intro i
    fin_cases i
    · exact ⟨1,by simp [rowAt,optionAt,pointY]⟩
    exact ⟨0,by simp [rowAt,optionAt,pointX]⟩
  rintro ⟨j,h⟩
  have u := h j
  fin_cases j <;> simp [rowAt,optionAt,pointX,pointY] at u

theorem listed :
    (∀ i, ∃ f ∈ ([x,y] : List Plane), IsUnit (rowAt i f)) ∧
    (¬ ∃ f ∈ ([x,y] : List Plane), ∀ i, IsUnit (rowAt i f)) ∧
    x+y ∈ Ideal.span ({x,y} : Set Plane) ∧ ∀ i, IsUnit (rowAt i (x+y)) := by
  refine ⟨?_,?_,Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)),?_⟩
  · intro i
    obtain ⟨j,h⟩ := twoRows.1 i
    exact ⟨optionAt j,by unfold optionAt; split <;> simp,h⟩
  · rintro ⟨f,hf,h⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact twoRows.2 ⟨0,by simpa [optionAt] using h⟩
    exact twoRows.2 ⟨1,by simpa [optionAt] using h⟩
  intro i
  fin_cases i <;> simp [rowAt,pointX,pointY]
/-- Exact Crosses, including the empty index set, in every finite dimension. -/
theorem coordinateControl (d : ℕ) (S : Set (Fin d)) :
    Crosses ℚ d (fun P : Ideal (Small ℚ d) => ∃ i ∈ S, X i ∈ P) := by
  let f := AlgHom.id ℚ (Small ℚ d)
  have op : OpenImage f :=
    ⟨Function.injective_id,fun a => ⟨a,1,by simp [f],by simp [f]⟩⟩
  refine openCrosses op (X '' S) _ ?_ ?_
  · intro P _
    constructor
    · rintro ⟨i,hi,h⟩
      exact ⟨_,⟨i,hi,rfl⟩,h⟩
    rintro ⟨_,⟨i,hi,rfl⟩,h⟩
    exact ⟨i,hi,h⟩
  intro k _ r
  refine ⟨X,Finset.univ.filter (fun i => i ∈ S ∧ r (X i) = 0),
    affineParameters (AlgEquiv.refl (R := ℚ) (A₁ := Small ℚ d)) r,?_⟩
  intro a
  constructor
  · rintro ⟨⟨i,m,rfl⟩,z⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m,z⟩,rfl⟩
  rintro ⟨i,m,rfl⟩
  exact ⟨⟨i,(Finset.mem_filter.mp m).2.1,rfl⟩,(Finset.mem_filter.mp m).2.2⟩

theorem legal : Crosses ℚ 2 loss := by
  have eq : loss = fun P : Ideal Plane => ∃ i ∈ (Set.univ : Set (Fin 2)), X i ∈ P := by
    funext P
    apply propext
    rw [loss,reciprocal,reciprocal]
    constructor
    · rintro (h|h)
      · exact ⟨0,Set.mem_univ _,h⟩
      exact ⟨1,Set.mem_univ _,h⟩
    rintro ⟨i,_,h⟩
    fin_cases i
    · exact .inl h
    exact .inr h
  rw [eq]
  exact coordinateControl _ _

theorem empty : Crosses ℚ 4 (fun _ : Ideal (Small ℚ 4) => False) := by
  simpa only [Set.notMem_empty,false_and,exists_false] using coordinateControl 4 ∅

theorem four : Crosses ℚ 4 (fun P : Ideal (Small ℚ 4) => ∃ i ∈ (Set.univ : Set (Fin 4)), X i ∈ P) :=
  coordinateControl _ _

end Controls
end R31Boundary80.Freeze
end
