import Tail69Freeze02
import R31Tail69
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Tail69
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData Criterion)
open R31Centres67 R31Arrangement68

namespace Check69

theorem legal : Freeze69.Legal := by
  unfold Freeze69.Legal
  intro p y
  let z : ℚ × (ℕ → ℚ) := (1,fun i => if i = 0 then 1 else 0)
  let t : ℚ × (ℕ → ℚ) := (1,fun _ => 1)
  have hit : z ∈ locus 3 [y,p] := by norm_num [locus,lin,z,y,p]
  have hp : t ∈ locus 3 [p] := by simp [locus,lin,t,p]
  have non (c) (h : c ∈ axes ℚ 3) : locus 3 [p] ≠ locus 3 [c] := by
    intro same
    have h' : t ∈ locus 3 [c] := same ▸ hp
    rcases List.mem_cons.mp h with rfl|h
    · simp [t,locus,lin] at h'
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp [t,locus,lin] at h'
  refine ⟨⟨?_,?_,⟨z,hit⟩,p,by simp,non,y,by simp,?_⟩,?_,?_,2,-1,by norm_num⟩
  · intro zero
    have ev := congrArg (MvPolynomial.eval (fun _ => (0:ℚ))) zero
    norm_num [p] at ev
  · apply List.mem_sublists.mpr
    change [y,p].Sublist [1,X 0,y,X 2,p,p,p]
    exact .cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ (List.nil_sublist _)))))
  · exact non y (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨1,List.mem_range.mpr (by decide),rfl⟩))
  · intro e w; ring
  intro e w; ring

theorem near : Freeze69.Near := by
  refine ⟨⟨0,1,1,0,by norm_num⟩,?_⟩
  intro K _ α q H a j ha hj J im
  exact cancelled (G := [1,0]) (k := 1) ha (by change 1 < 2;decide) hj
    (by simp [atRow,inc]) im

open R31Centres67.PivotRing

theorem cubeControl (j : Fin 2) (p : BigRing ℚ (Fin 2)) :
    let x : BigRing ℚ (Fin 2) := X (Sum.inl j)
    p ∈ RingHom.ker (PivotRing.chart ℚ j) ↔
      ∃ n : ℕ, (x^3*x)^n * p ∈ rawLinear j (x^3) := by
  intro x
  exact linearSat j _ (by simp [x,PivotRing.chart,substDir]) p

/-- A common torus evaluation at which both opposite ratios are defined
and the strict graph meets z=-1. Only the torus equation of q is used. -/
def TwoProper {K : Type} [Field K] (α : K) (q : R31Query57.Request) : Prop :=
  let p : RingP K := (X 0 - 2)^3
  let H : Rows K q := [1]
  let V := tensorRows q H (block q p)
  ∃ τ : RingP K →+* K, ∀ k < 2,
    ∃ J ρ, ImageIdeal α q V (joined 2 (0,0) k) J ∧ (1 : RingP K) ∉ J ∧
      Ratio α q V (joined 2 (0,0) k) τ ρ ∧ ρ (other q (0,0) k) = -1

theorem twoProper {K : Type} [Field K] [NumberField K] {α : K} {σ : K →+* ℂ}
    {q : R31Query57.Request} (hi : InputData σ α q) : TwoProper α q := by
  unfold TwoProper
  intro p H V
  let τ := MvPolynomial.eval (fun _ : ℕ => (1:K))
  have same (b : RingP K) : τ (inc (shrink q b)) = τ b := by
    induction b using MvPolynomial.induction_on with
    | C c => simp [inc,shrink]
    | add a b h g => rw [shrink,map_add,inc,map_add,map_add,map_add];exact congrArg₂ (· + ·) h g
    | mul_X a i h =>
      simp only [inc,shrink,τ,map_mul,rename_X,eval_X,mul_one] at h ⊢
      exact h
  have prod (n : ℕ) : τ (productX K n) = 1 := by
    simp [τ,productX,map_list_prod,List.map_map,Function.comp_def,List.map_const']
  have tor : τ (readP α (torusEq q)) = 0 := by
    rw [torus_read hi.isolated,map_sub,map_mul,prod,map_one]
    simp [τ]
  have values (k) (hk : k < 2) : τ (R31Centres67.entry q V (slot q (joined 2 (0,0) k))) =
      if k = 0 then 1 else -1 := by
    change τ (R31Centres67.entry q (tensorRows q H (block q p)) (crossSlot q 2 0 k 0)) = _
    have ht : 0 < H.length := by change 0 < 1;decide
    rw [show crossSlot q 2 0 k 0 = crossSlot q (block q p).length 0 k 0 from rfl,
      crossEntry ht (show k < (block q p).length from hk) (Nat.succ_pos _),
      atSlot ht (Nat.succ_pos _),coordP,mul_one,show atRow q H 0 = 1 by simp [H,atRow,inc],one_mul]
    interval_cases k
    · change τ (inc (shrink q (productX K (dimQ q)))) = 1
      rw [same,prod]
    change τ (inc (shrink q (ground K q * p))) = -1
    rw [same,map_mul,ground,prod]
    norm_num [τ,p]
  refine ⟨τ,?_⟩
  intro k hk
  let w := joined 2 (0,0) k
  let t := τ (R31Centres67.entry q V (slot q w))
  have nt : t ≠ 0 := by
    unfold t w;rw [values k hk];split <;> simp
  let ρ : RingP K →+* K := eval₂Hom (τ.comp C) (fun i => τ (R31Centres67.entry q V i) / t)
  have pt : Ratio α q V w τ ρ := by
    refine ⟨tor,nt,fun c => by simp [ρ],?_⟩
    intro i _
    change ρ (X i) * t = _
    simp [ρ,div_mul_cancel₀ _ nt]
  obtain ⟨J,im,_⟩ := (kernelLaw α q V V).2 w
  refine ⟨J,ρ,im,fun h => one_ne_zero (show (1:K) = 0 from
    (map_one ρ).symm.trans ((im _).mp h K τ ρ pt)),pt,?_⟩
  change ρ (X (slot q (joined 2 (0,0) (1-k)))) = -1
  simp only [ρ,eval₂Hom_X',t,w,values _ (by omega : 1-k < 2),values k hk]
  interval_cases k <;> norm_num

theorem observedControl (g : Solver) :
    let a := seedState (Moving.datum 1) 0
    let r := observed (live_request g 1)
    letI := r.fld
    TwoProper r.α (ask a) := by
  intro a r
  let := r.fld
  let := r.nf
  exact twoProper r.input

theorem simultaneousUse (h : Supply) : Freeze69.SimultaneousGoal := by
  intro g a aw st req bad large sp r
  let := r.fld
  let := r.nf
  obtain ⟨L,S,sl,sch,ready⟩ := h g a aw st req bad large sp
  obtain ⟨C,_,good,im⟩ := uniformRows r.input sl ready
  exact ⟨L,S,sl,sch,plan (ask a) L C,good,im⟩

theorem original (h : Supply) : Freeze69.Target := remaining h
theorem atSplit (h : Supply) : R31Centres67.SplitFallback := (ofTail (original h)).2

theorem strongest (h : Supply) :
    Freeze69.SimultaneousGoal ∧ R31Arrangement68.Remaining ∧
    R31Arrangement68.Strong ∧ R31Centres67.SplitFallback ∧ Freeze69.EndType :=
  ⟨simultaneousUse h,original h,Freeze69.consume (original h)⟩

theorem finalApplication (h : Supply) (o : R31Plane68.Outside)
    (roots : HighRoots) (children : HighChildren) (spec : solveSpec) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  (strongest h).2.2.2.2 o roots children spec

#check (legal : Freeze69.Legal)
#check (near : Freeze69.Near)
#check (remaining : Supply → Freeze69.Target)
#check (original : Supply → R31Arrangement68.Remaining)
#check (atSplit : Supply → SplitFallback)
#check (simultaneousUse : Supply → Freeze69.SimultaneousGoal)
#check (finalApplication : Supply → Freeze69.EndType)
#check (R31Arrangement68.checkedUse : R31Arrangement68.Remaining → PlaneFallback → Criterion →
  HighRoots → HighChildren → solveSpec → R31ShiftFreeze66.Full)
#check (R31NewtonJoin68.newton : R31Faces66.NewtonStep)
#check (R31Walk57.positive_iff : solveSpec ↔ ∃ g : Solver, Partrec g ∧ Positive g)
end Check69
set_option pp.universes true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.letVarTypes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 20000000

#check @R31Tail69.Freeze69.Target
#print R31Tail69.Freeze69.Target
#print axioms R31Tail69.Freeze69.Target
#check @R31Tail69.Freeze69.SimultaneousGoal
#print R31Tail69.Freeze69.SimultaneousGoal
#print axioms R31Tail69.Freeze69.SimultaneousGoal
#check @R31Tail69.Freeze69.Legal
#print R31Tail69.Freeze69.Legal
#print axioms R31Tail69.Freeze69.Legal
#check @R31Tail69.Freeze69.Near
#print R31Tail69.Freeze69.Near
#print axioms R31Tail69.Freeze69.Near
#check @R31Tail69.Freeze69.EndType
#print R31Tail69.Freeze69.EndType
#print axioms R31Tail69.Freeze69.EndType
#check @R31Tail69.Freeze69.consume
#print R31Tail69.Freeze69.consume
#print axioms R31Tail69.Freeze69.consume
#check @R31Tail69.imagePrime
#print R31Tail69.imagePrime
#print axioms R31Tail69.imagePrime
#check @R31Tail69.chartMap
#print R31Tail69.chartMap
#print axioms R31Tail69.chartMap
#check @R31Tail69.num
#print R31Tail69.num
#print axioms R31Tail69.num
#check @R31Tail69.Common
#print R31Tail69.Common
#print axioms R31Tail69.Common
#check @R31Tail69.scaledNum
#print R31Tail69.scaledNum
#print axioms R31Tail69.scaledNum
#check @R31Tail69.cancelOn
#print R31Tail69.cancelOn
#print axioms R31Tail69.cancelOn
#check @R31Tail69.compareStep
#print R31Tail69.compareStep
#print axioms R31Tail69.compareStep
#check @R31Tail69.fibreX
#print R31Tail69.fibreX
#print axioms R31Tail69.fibreX
#check @R31Tail69.ground
#print R31Tail69.ground
#print axioms R31Tail69.ground
#check @R31Tail69.block
#print R31Tail69.block
#print axioms R31Tail69.block
#check @R31Tail69.blockPower
#print R31Tail69.blockPower
#print axioms R31Tail69.blockPower
#check @R31Tail69.productEq
#print R31Tail69.productEq
#print axioms R31Tail69.productEq
#check @R31Tail69.short
#print R31Tail69.short
#print axioms R31Tail69.short
#check @R31Tail69.blockEntries
#print R31Tail69.blockEntries
#print axioms R31Tail69.blockEntries
#check @R31Tail69.splitShort
#print R31Tail69.splitShort
#print axioms R31Tail69.splitShort
#check @R31Tail69.axisH
#print R31Tail69.axisH
#print axioms R31Tail69.axisH
#check @R31Tail69.axisT
#print R31Tail69.axisT
#print axioms R31Tail69.axisT
#check @R31Tail69.pencil
#print R31Tail69.pencil
#print axioms R31Tail69.pencil
#check @R31Tail69.evaluateHom
#print R31Tail69.evaluateHom
#print axioms R31Tail69.evaluateHom
#check @R31Tail69.pencilReads
#print R31Tail69.pencilReads
#print axioms R31Tail69.pencilReads
#check @R31Tail69.other
#print R31Tail69.other
#print axioms R31Tail69.other
#check @R31Tail69.pivotEquation
#print R31Tail69.pivotEquation
#print axioms R31Tail69.pivotEquation
#check @R31Tail69.strips
#print R31Tail69.strips
#print axioms R31Tail69.strips
#check @R31Tail69.plan
#print R31Tail69.plan
#print axioms R31Tail69.plan
#check @R31Tail69.planPower
#print R31Tail69.planPower
#print axioms R31Tail69.planPower
#check @R31Tail69.stripSequence
#print R31Tail69.stripSequence
#print axioms R31Tail69.stripSequence
#check @R31Tail69.pairRelation
#print R31Tail69.pairRelation
#print axioms R31Tail69.pairRelation
#check @R31Tail69.propagate
#print R31Tail69.propagate
#print axioms R31Tail69.propagate
#check @R31Tail69.axesDivide
#print R31Tail69.axesDivide
#print axioms R31Tail69.axesDivide
#check @R31Tail69.simple
#print R31Tail69.simple
#print axioms R31Tail69.simple
#check @R31Tail69.ratioDiv
#print R31Tail69.ratioDiv
#print axioms R31Tail69.ratioDiv
#check @R31Tail69.stripBoundary
#print R31Tail69.stripBoundary
#print axioms R31Tail69.stripBoundary
#check @R31Tail69.transfer
#print R31Tail69.transfer
#print axioms R31Tail69.transfer
#check @R31Tail69.FrameAt
#print R31Tail69.FrameAt
#print axioms R31Tail69.FrameAt
#check @R31Tail69.appendAxis
#print R31Tail69.appendAxis
#print axioms R31Tail69.appendAxis
#check @R31Tail69.finiteLocal
#print R31Tail69.finiteLocal
#print axioms R31Tail69.finiteLocal
#check @R31Tail69.EndFrames
#print R31Tail69.EndFrames
#print axioms R31Tail69.EndFrames
#check @R31Tail69.fromFrames
#print R31Tail69.fromFrames
#print axioms R31Tail69.fromFrames
#check @R31Tail69.divided
#print R31Tail69.divided
#print axioms R31Tail69.divided
#check @R31Tail69.homPower
#print R31Tail69.homPower
#print axioms R31Tail69.homPower
#check @R31Tail69.divideNext
#print R31Tail69.divideNext
#print axioms R31Tail69.divideNext
#check @R31Tail69.dividedReads
#print R31Tail69.dividedReads
#print axioms R31Tail69.dividedReads
#check @R31Tail69.bothCharts
#print R31Tail69.bothCharts
#print axioms R31Tail69.bothCharts
#check @R31Tail69.localBlowup
#print R31Tail69.localBlowup
#print axioms R31Tail69.localBlowup
#check @R31Tail69.rawLinear
#print R31Tail69.rawLinear
#print axioms R31Tail69.rawLinear
#check @R31Tail69.linearSat
#print R31Tail69.linearSat
#print axioms R31Tail69.linearSat
#check @R31Tail69.linearImage
#print R31Tail69.linearImage
#print axioms R31Tail69.linearImage
#check @R31Tail69.form
#print R31Tail69.form
#print axioms R31Tail69.form
#check @R31Tail69.direction
#print R31Tail69.direction
#print axioms R31Tail69.direction
#check @R31Tail69.linearGraph
#print R31Tail69.linearGraph
#print axioms R31Tail69.linearGraph
#check @R31Tail69.node
#print R31Tail69.node
#print axioms R31Tail69.node
#check @R31Tail69.nodeTransition
#print R31Tail69.nodeTransition
#print axioms R31Tail69.nodeTransition
#check @R31Tail69.nodeSat
#print R31Tail69.nodeSat
#print axioms R31Tail69.nodeSat
#check @R31Tail69.nodeObstruction
#print R31Tail69.nodeObstruction
#print axioms R31Tail69.nodeObstruction
#check @R31Tail69.shortMul
#print R31Tail69.shortMul
#print axioms R31Tail69.shortMul
#check @R31Tail69.shortRaw
#print R31Tail69.shortRaw
#print axioms R31Tail69.shortRaw
#check @R31Tail69.affineRows
#print R31Tail69.affineRows
#print axioms R31Tail69.affineRows
#check @R31Tail69.affineRead
#print R31Tail69.affineRead
#print axioms R31Tail69.affineRead
#check @R31Tail69.affineStep
#print R31Tail69.affineStep
#print axioms R31Tail69.affineStep
#check @R31Tail69.ReadyFrames
#print R31Tail69.ReadyFrames
#print axioms R31Tail69.ReadyFrames
#check @R31Tail69.uniformRows
#print R31Tail69.uniformRows
#print axioms R31Tail69.uniformRows
#check @R31Tail69.stages
#print R31Tail69.stages
#print axioms R31Tail69.stages
#check @R31Tail69.ordered
#print R31Tail69.ordered
#print axioms R31Tail69.ordered
#check @R31Tail69.scheduledTail
#print R31Tail69.scheduledTail
#print axioms R31Tail69.scheduledTail
#check @R31Tail69.Supply
#print R31Tail69.Supply
#print axioms R31Tail69.Supply
#check @R31Tail69.remaining
#print R31Tail69.remaining
#print axioms R31Tail69.remaining
#check @R31Tail69.splitFallback
#print R31Tail69.splitFallback
#print axioms R31Tail69.splitFallback
#check @R31Tail69.Check69.legal
#print R31Tail69.Check69.legal
#print axioms R31Tail69.Check69.legal
#check @R31Tail69.Check69.near
#print R31Tail69.Check69.near
#print axioms R31Tail69.Check69.near
#check @R31Tail69.Check69.cubeControl
#print R31Tail69.Check69.cubeControl
#print axioms R31Tail69.Check69.cubeControl
#check @R31Tail69.Check69.TwoProper
#print R31Tail69.Check69.TwoProper
#print axioms R31Tail69.Check69.TwoProper
#check @R31Tail69.Check69.twoProper
#print R31Tail69.Check69.twoProper
#print axioms R31Tail69.Check69.twoProper
#check @R31Tail69.Check69.observedControl
#print R31Tail69.Check69.observedControl
#print axioms R31Tail69.Check69.observedControl
#check @R31Tail69.Check69.simultaneousUse
#print R31Tail69.Check69.simultaneousUse
#print axioms R31Tail69.Check69.simultaneousUse
#check @R31Tail69.Check69.original
#print R31Tail69.Check69.original
#print axioms R31Tail69.Check69.original
#check @R31Tail69.Check69.atSplit
#print R31Tail69.Check69.atSplit
#print axioms R31Tail69.Check69.atSplit
#check @R31Tail69.Check69.strongest
#print R31Tail69.Check69.strongest
#print axioms R31Tail69.Check69.strongest
#check @R31Tail69.Check69.finalApplication
#print R31Tail69.Check69.finalApplication
#print axioms R31Tail69.Check69.finalApplication
#print R31Centres67.PowerRow
#print R31Centres67.ImageIdeal
#print R31Arrangement68.Saturated
#print R31Image68.SupportAt
#print R31Image68.PrimeSupport
#print R31Arrangement68.Remaining
#print R31Arrangement68.Strong
#print R31Plane68.Outside
#print R31Centres67.HighRoots
#print R31Centres67.HighChildren
#print R31ShiftFreeze66.Full
#print R31Assembly64.ServiceResult
#print R31Recipes58.primeGuard
#print OAI.NumberTheory.EffectiveVojta.Solvers.solveSpec
#print R31Arrangement68.checkedUse
#print axioms R31Arrangement68.checkedUse
end R31Tail69
end
