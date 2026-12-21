import R31Resolve71Apply
import R31Bridge71Apply
import R31Incidence71Apply

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Children72.Freeze
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Successors57 (Context Grid cache weights derived euler_restore)
open R31Faces66 (Bad offGrid)
open R31Repair67 (Sq)
open R31Centres67 (Split)
open R31Image68 R31Histories70
open R31Resolve71 (Matches Elsewhere)

/-- The child quantifier is over the ordered output of this very job. -/
def Target : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve service) discriminant t →
  ∀ j ∈ runOnce f (serve service) discriminant (install (payload t)),
  ∀ i ∈ (Ready.run (planOf j)).2, ∀ b ∈ openState (install (payload (false,i))),
    Away b → (¬ ∃ j', j' ∈ execute f (serve service) discriminant b) →
    ∀ req : Required f b, Bad req → ¬ Sq req → 4 ≤ dimQ (ask b) → ¬ Split req →
      ¬ Matches req → AtResolution req

theorem locked : Target ↔ OnChildren @Elsewhere := Iff.rfl
theorem literal : Target ↔ R31Image68.Freeze.ChildrenLiteral @Elsewhere := Iff.rfl

def Consumer : Prop :=
  Target → OnRoots @Elsewhere → R31Seven70.Guarded @R31Incidence71.Supply →
    R31Bridge71.Frames → solveSpec →
    R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
      R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full

theorem consume (child : Target) (roots : OnRoots @Elsewhere)
    (supply : R31Seven70.Guarded @R31Incidence71.Supply)
    (frames : R31Bridge71.Frames) (hs : solveSpec) :
    R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
      R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  R31Resolve71.Apply.strongest roots (locked.mp child) (R31Incidence71.Apply.original supply)
    (R31Bridge71.toBridge frames) hs

def source := seedState offGrid 0
def tag : Tag := (true,Encodable.encode (seed56 offGrid 0))
def probe : Solver := fun _ => Part.some ((0,[]),1)

def Edge (f : Solver) (tag : Tag) (source : State) : Prop :=
  ∃ j ∈ runOnce f (serve service) discriminant (install (payload tag)),
    ∃ i ∈ (Ready.run (planOf j)).2,
      R31Roots57.Path f (serve service) discriminant (false,i) ∧
      ∃ b ∈ openState (install (payload (false,i))),
        Observed b none ∧ b.1.2.1.toFinset.Nonempty ∧
        b.1.2.1.toFinset ⊂ source.1.2.1.toFinset ∧ fieldQ (ask b) = fieldQ (ask source)

def Live (f : Solver) : Prop :=
  live offGrid = true ∧ 0 < period56 offGrid ∧
  R31Roots57.Path f (serve service) discriminant tag ∧
  source ∈ openState (install (payload tag)) ∧ Required f source ∧
  Edge f tag source

/-- The live antecedent really manufactures an installed Euler successor. -/
theorem advance {f : Solver} {tag : Tag} {source : State}
    (path : R31Roots57.Path f (serve service) discriminant tag)
    (op : source ∈ openState (install (payload tag))) (req : Required f source)
    (done : ∃ j, j ∈ execute f (serve service) discriminant source) :
    Edge f tag source := by
  obtain ⟨_,hn,K,fld,nf,σ,α,z,c,o,n,ambient,V,v,p,a,G,r,g,fixd,hx,_⟩ := req
  obtain ⟨j,hj⟩ := done
  simp only [R31Walk57.execute,hn,Bool.cond_false] at hj
  obtain ⟨ret,hret,hbill⟩ := Part.mem_bind_iff.mp hj
  obtain ⟨dom,_⟩ := hbill
  let Δ := (discriminant source.2.1).get dom
  let job := billJob source.1 source.2 ret.1.2 Δ ret.2.toNat
  have real : job ∈ execute f (serve service) discriminant source := by
    simp only [R31Walk57.execute,hn,Bool.cond_false]
    exact Part.mem_bind_iff.mpr ⟨ret,hret,Part.mem_map (readBill source ret) ⟨dom,rfl⟩⟩
  have call : job ∈ runOnce f (serve service) discriminant (install (payload tag)) :=
    Part.mem_bind_iff.mpr ⟨source,op,real⟩
  let e := weights source.1.2.1 source.2.2.2.2.2.2 r
  let x := diff (cache source.1 source.2 ret.1.2) e
  let i := Encodable.encode x
  have len : source.2.2.2.2.1.length = r := hx.2.2.2.2.2.1.1
  have mem : i ∈ (Ready.run (planOf job)).2 := by
    unfold i x e
    rw [← len]
    exact List.mem_cons_self
  have seen := euler_seen hx hn ret.1.2 none (by simp)
  obtain ⟨b,hb,_,obs⟩ := keep_fixed fixd seen
  change b ∈ openState (install (payload (false,i))) at hb
  refine ⟨job,call,i,mem,.edge path call mem,b,hb,obs,?_⟩
  unfold i x at hb
  rw [(open_child _).1,euler_restore] at hb
  have eq := Part.mem_unique hb (Part.mem_map _ (Part.mem_some _))
  have ca := hx.2.2.2.2.2.2.2.1
  obtain ⟨_,_,⟨u,hu,zu⟩,w,hw,nw⟩ := R31Successors57.weights_spec ca (many ca.1 hn)
  rw [eq]
  change x.2.1.toFinset.Nonempty ∧ x.2.1.toFinset ⊂ source.1.2.1.toFinset ∧ _
  unfold x
  rw [Ready.support]
  change (source.1.2.1.toFinset.filter (fun l => weight e l ≠ 0)).Nonempty ∧
    source.1.2.1.toFinset.filter (fun l => weight e l ≠ 0) ⊂ source.1.2.1.toFinset ∧ _
  exact ⟨⟨w,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw,nw⟩⟩,
    ⟨Finset.filter_subset _ _,fun sub => (Finset.mem_filter.mp
      (sub (List.mem_toFinset.mpr hu))).2 zu⟩,rfl⟩

theorem edgeOfReply (f : Solver) (req : Required f source)
    (done : ∃ j, j ∈ execute f (serve service) discriminant source) : Live f := by
  have path : R31Roots57.Path f (serve service) discriminant tag :=
    .root offGrid 0 R31Repair67.repaired.1 (period_pos _)
  have op : source ∈ openState (install (payload tag)) := by
    rw [show openState (install (payload tag)) = Part.some source from (open_root offGrid 0).1]
    exact Part.mem_some _
  refine ⟨R31Repair67.repaired.1,period_pos _,path,op,req,?_⟩
  exact advance path op req done

theorem probeDone {source : State} (req : Required probe source)
    (cert : Certified (ask source)) :
    ∃ j, j ∈ execute probe (serve service) discriminant source := by
  obtain ⟨h,hh,_⟩ := terminates cert
  obtain ⟨_,hn,K,fld,nf,σ,α,z,c,o,n,ambient,V,v,p,a,G,r,g,fixd,hx,_⟩ := req
  have hd : (NumberField.discr K).natAbs ∈ discriminant source.2.1 := by
    rw [hx.1]
    exact disc_spec fixd.1.1 fixd.1.2.1 (scene_dim fixd.1)
  change alone source.1.2.1 = false at hn
  have hr : ((0,[]),1) ∈ reply probe (serve service) source :=
    Part.mem_bind_iff.mpr ⟨_,Part.mem_map (fill (ask source)) hh,Part.mem_some _⟩
  simp only [R31Walk57.execute,hn,Bool.cond_false]
  exact ⟨_,Part.mem_bind_iff.mpr ⟨_,hr,Part.mem_map (readBill source ((0,[]),1)) hd⟩⟩

/-- No existence of a positive solver is used for this unconditional run.
The constant test reply makes no claim to satisfy Positive. -/
theorem legal : Live probe := by
  obtain ⟨req,_,all⟩ := R31Repair67.repaired.2 probe 0 (period_pos _)
  have cert := (equivalence probe source req).mp (all req).2.2
  exact edgeOfReply probe req (probeDone req cert)

theorem positiveLive (f : Solver) (hr : Partrec f) (hp : Positive f) : Live f := by
  obtain ⟨req,_,all⟩ := R31Repair67.repaired.2 f 0 (period_pos _)
  exact edgeOfReply f req ((execution_iff hr hp req).mpr (all req).2.2)

/-- Same live index, same payload and open state. Flipping the job flag removes it. -/
theorem near :
    ∃ j ∈ runOnce probe (serve service) discriminant (install (payload tag)),
      ∃ i ∈ (Ready.run (planOf j)).2, ∃ b ∈ openState (install (payload (false,i))),
        Observed b none ∧ i ∉ (Ready.run (planOf (true,j.2))).2 := by
  obtain ⟨_,_,_,_,_,j,hj,i,hi,_,b,hb,obs,_⟩ := legal
  exact ⟨j,hj,i,hi,b,hb,obs,List.not_mem_nil⟩

/-- A separate component example. The first row dies, four rows survive,
and zero padding in the first surviving polynomial is intentional. -/
def grid : Grid := [([0,0],[intF 1]),([1,0],[intF 1,intF 1,intF 0,intF 0]),
  ([2,0],[intF (-1)]),([3,0],[([(0,1)],[(0,3)])]),([1,1],[intF 1])]
def frame (c : FieldCode) : Context :=
  (c,[intF 2,intF 3],(true,0),[intF 2,intF 3],eye 2,grid)
def node : Node := ([],[0,1,2,3,4],1,0)
def step (c : FieldCode) := billJob node (frame c) [] 0 1
def child (c : FieldCode) : State :=
  (diff (cache node (frame c) []) (weights node.2.1 grid 2),
    c,(frame c).2.1,(true,0),(frame c).2.2.2.1,eye 2,derived node.2.1 grid 2)
def code (c : FieldCode) := Encodable.encode (child c).1

theorem boundary (c : FieldCode) :
    let L := (Ready.run (planOf (step c))).2
    L = [code c] ∧ L[0]? = some (code c) ∧ L[1]? = none ∧ code c ∈ L ∧
    child c ∈ openState (install (payload (false,code c))) ∧
    weights node.2.1 grid 2 = [0,1,2,3,1] ∧ (child c).1.2.1 = [1,2,3,4] ∧
    (child c).1.2.1[3]? = some 4 ∧ (child c).1.2.1[4]? = none ∧
    alone (child c).1.2.1 = false ∧ dimQ (ask (child c)) = 4 := by
  intro L
  have one : L = [code c] := rfl
  have opened : child c ∈ openState (install (payload (false,code c))) := by
    rw [code,(open_child (child c).1).1]
    change child c ∈ Part.map _ (R31Successors57.restore
      (diff (cache node (frame c) []) (weights node.2.1 grid 2)))
    rw [euler_restore]
    exact Part.mem_map _ (Part.mem_some _)
  exact ⟨one,rfl,rfl,List.mem_cons_self,opened,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The last bounded chart exists. Row zero of a different covering
system cannot normalize even against its last row. -/
theorem zeroPivot :
    ∃ q : Request, dimQ q = 4 ∧
    ∃ _ : IsDomain (Laurent (0:ℚ) q),
    let t := algebraMap (Laurent (0:ℚ) q) (FractionRing (Laurent (0:ℚ) q))
    letI := (t.comp (R31Model69.scalar (0:ℚ) q)).toAlgebra
    let H : ℕ → Laurent (0:ℚ) q := fun i => if i = 0 then 0 else 1
    let e := pairMap t 2 H (0,0)
    ChartTest t 59 (R31Resolve71.tuple (0:ℚ) q) (58,4) ∧
      Cover 2 H ∧ H 0 = 0 ∧ H 1 ≠ 0 ∧
        e.rangeRestrict (rowVar ℚ 2 (dimQ q+1) 0) ≠ 1 ∧
        e (rowVar ℚ 2 (dimQ q+1) 1) * t (H 0) ≠ t (H 1) := by
  obtain ⟨q,hd,_,_,_,dom,_,_,all⟩ := R31Resolve71.trial
  let t := algebraMap (Laurent (0:ℚ) q) (FractionRing (Laurent (0:ℚ) q))
  refine ⟨q,hd,dom,((all _ t (IsFractionRing.injective _ _)).2 (58,4) (by decide)
    (by change 4 < dimQ q + 1; rw [hd]; decide)),R31Resolve71.Freeze.boundary t⟩

#check (consume : Consumer)
#check (R31Resolve71.resolvedHistories :
  OnRoots @R31Resolve71.Selected ∧ OnChildren @R31Resolve71.Selected)
#check (R31Resolve71.reduction : OnRoots @Elsewhere → OnChildren @Elsewhere →
  R31Resolve71.Freeze.Target)
end R31Children72.Freeze
end
