import R31Children72Apply

set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Installed76.Freeze
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Successors57 (Context Grid cache weights derived euler_restore)
open R31Faces66 (Bad)
open R31Repair67 (Sq)
open R31Centres67 (Split)
open R31Image68 R31Histories70 R31Children72
open R31Resolve71 (Matches Elsewhere)
open R31Children72.Freeze (node child step code probe source tag)

def Target : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve service) discriminant t →
  ∀ j ∈ runOnce f (serve service) discriminant (install (payload t)),
  ∀ i ∈ (Ready.run (planOf j)).2, ∀ b ∈ openState (install (payload (false,i))),
    Away b → (¬ ∃ j', j' ∈ execute f (serve service) discriminant b) →
    ∀ req : Required f b, Bad req → ¬ Sq req → 4 ≤ dimQ (ask b) → ¬ Split req →
      ¬ Matches req → Installed f t j b → 1 < (active b).toFinset.card →
      ¬ Predicts req t j → False

theorem locked : Target ↔ R31Children72.Residual := Iff.rfl

def Consumer : Prop :=
  Target → OnRoots @Elsewhere → R31Seven70.Guarded @R31Incidence71.Supply →
    R31Bridge71.Frames → solveSpec →
    R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
      R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full

theorem children (h : Target) : OnChildren @Elsewhere := R31Children72.split.mp (locked.mp h)

theorem consume (h : Target) (root : OnRoots @Elsewhere)
    (g : R31Seven70.Guarded @R31Incidence71.Supply) (frames : R31Bridge71.Frames)
    (spec : solveSpec) :
    R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
      R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  R31Children72.Apply.strongest root (locked.mp h) g frames spec

/-- An actual installed path for the inherited probe. No Positive assertion. -/
theorem pathControl :
    R31Roots57.Path probe (serve service) discriminant tag ∧ Required probe source ∧
    R31Children72.Freeze.Edge probe tag source :=
  ⟨R31Children72.Freeze.legal.2.2.1, R31Children72.Freeze.legal.2.2.2.2.1,
    R31Children72.Freeze.legal.2.2.2.2.2⟩

/-- Genuine bill and opened Euler component. No solver path claimed here. -/
theorem legal :
    ∃ c : FieldCode, Isolates c 0 ∧ code c ∈ (Ready.run (planOf (step c))).2 ∧
      child c ∈ openState (install (payload (false,code c))) ∧
      Track (Example.parent c) (child c) [] ∧
      (active (Example.parent c)).toFinset.card = 5 ∧
      (active (child c)).toFinset.card = 4 ∧ 1 < (active (child c)).toFinset.card ∧
      dimQ (ask (child c)) = 4 := by
  obtain ⟨c,hc,mem,op,five,four,e,_⟩ := Example.model
  exact ⟨c,hc,mem,op,⟨rfl,rfl,.inl e⟩,five,four,by rw [four]; decide,rfl⟩

def damaged (c : FieldCode) : State := ((child c).1,c,[],(child c).2.2.2)

/-- The field and every Euler equality survive removal of the origin list. -/
theorem near : ∃ c : FieldCode, Isolates c 0 ∧
    fieldQ (ask (damaged c)) = fieldQ (ask (Example.parent c)) ∧
    Euler (Example.parent c) (damaged c) ∧
    (damaged c).2.2.1 ≠ (Example.parent c).2.2.1 ∧
    ¬ Track (Example.parent c) (damaged c) [] := by
  obtain ⟨c,hc,_⟩ := legal
  have bad : (damaged c).2.2.1 ≠ (Example.parent c).2.2.1 := by
    change ([] : List Fr) ≠ [intF 2,intF 3]
    exact fun h => nomatch h
  exact ⟨c,hc,rfl,Example.edge c,bad,fun h => bad h.2.1⟩

def withSupport (c : FieldCode) (s : List ℕ) : State :=
  (([],s,1,0),(child c).2)

/-- Duplicates do not push one distinct label past the stopping guard. -/
theorem boundary : ∃ c : FieldCode, Isolates c 0 ∧
    let one := withSupport c [1,1]
    let two := withSupport c [1,2]
    (active one).toFinset.card = 1 ∧ ¬ 1 < (active one).toFinset.card ∧
    alone (active one) = true ∧ (∀ f : Solver, ¬ Required f one) ∧
    (active two).toFinset.card = 2 ∧ 1 < (active two).toFinset.card ∧
    alone (active two) = false := by
  obtain ⟨c,hc,_⟩ := legal
  refine ⟨c,hc,?_⟩
  intro one two
  have n : (active one).toFinset.card = 1 := by change [1,1].toFinset.card = 1; decide
  have m : (active two).toFinset.card = 2 := by change [1,2].toFinset.card = 2; decide
  exact ⟨n,by rw [n]; decide,rfl,fun _ h => (by rw [n]; decide : ¬ 1 < (active one).toFinset.card)
    (noSingleton h),m,by rw [m]; decide,rfl⟩

/-- An independent rank-three grid with a mixed surviving exponent. -/
def mixedGrid : Grid :=
  [([0,0,0],[intF 1]),([1,0,0],[intF 1,intF 1]),
   ([2,0,0],[intF (-1)]),([3,0,0],[([(0,1)],[(0,3)])]),([1,1,1],[intF 1])]
def frame3 (c : FieldCode) : Context :=
  (c,[intF 2,intF 3,intF 5],(true,0),[intF 2,intF 3,intF 5],eye 3,mixedGrid)
def parent3 (c : FieldCode) : State := (node,frame3 c)
def child3 (c : FieldCode) : State :=
  (diff (cache node (frame3 c) []) (weights node.2.1 mixedGrid 3),
   c,(frame3 c).2.1,(true,0),(frame3 c).2.2.2.1,eye 3,derived node.2.1 mixedGrid 3)
def index3 (c : FieldCode) := Encodable.encode (child3 c).1

/-- This component really opens, but equal-dimension transport from the
four-variable component cannot even be instantiated. -/
theorem dimension (c : FieldCode) :
    index3 c ∈ (Ready.run (planOf (billJob node (frame3 c) [] 0 1))).2 ∧
    child3 c ∈ openState (install (payload (false,index3 c))) ∧
    Track (parent3 c) (child3 c) [] ∧
    active (child3 c) = [1,2,3,4] ∧ dimQ (ask (child3 c)) = 5 ∧
    (¬ ∃ d, dimQ (ask (child c)) = d ∧ dimQ (ask (child3 c)) = d) ∧
    ¬ Orbit (0:ℚ) (ask (child3 c)) := by
  have op : child3 c ∈ openState (install (payload (false,index3 c))) := by
    rw [index3,(open_child (child3 c).1).1]
    change child3 c ∈ Part.map _ (R31Successors57.restore
      (diff (cache node (frame3 c) []) (weights node.2.1 mixedGrid 3)))
    rw [euler_restore]
    exact Part.mem_map _ (Part.mem_some _)
  have e : Euler (parent3 c) (child3 c) := by
    refine ⟨rfl,rfl,rfl,?_,rfl⟩
    exact (show [1,2,3,4].toFinset ⊂ [0,1,2,3,4].toFinset by decide)
  have diffDim : dimQ (ask (child c)) ≠ dimQ (ask (child3 c)) := by change (4:ℕ) ≠ 5; decide
  exact ⟨List.mem_cons_self,op,⟨rfl,rfl,.inl e⟩,rfl,rfl,
    fun ⟨_,h,k⟩ => diffDim (h.trans k.symm),fun o => diffDim o.1.symm⟩

#check (consume : Consumer)
#check (children : R31Children72.Residual → OnChildren @Elsewhere)
#check (R31Children72.Apply.strongest : R31Children72.Apply.Final)
end R31Installed76.Freeze
end
