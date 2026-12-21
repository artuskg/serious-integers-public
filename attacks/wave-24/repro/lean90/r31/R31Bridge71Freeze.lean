import Refine70Apply
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Bridge71
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad Star gap peak dropPeak)
open R31Centres67 R31Arrangement68 R31Tail69
open R31Repair67 (SmallInc)
open R31Image68 (trim)
open R31Centres67 (entry)
open R31Refine70
def Target : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      ∀ L S, splitList r.α (ask a) L → Schedule (dimQ (ask a)-1) L S →
        R31Refine70.Geometry r.α (ask a) (grow (ask a) (startRows (ask a) L)
          (S.map (packet (ask a)))) L

theorem locked : Target ↔ R31Refine70.Bridge := Iff.rfl

/-- Original schedule quantifier, solver and both endpoint routes. -/
theorem consume (h : Target) :
    Supply ∧ Freeze69.SimultaneousGoal ∧ R31Arrangement68.Remaining ∧
    R31Arrangement68.Strong ∧ SplitFallback ∧ Freeze69.EndType ∧ Combined := by
  have s := supplyOfBridge h
  obtain ⟨w,_,p,f,_⟩ := Check69.strongest s
  exact ⟨s,w,remaining s,p,f,Check69.finalApplication s,R31Refine70.endpoint h⟩

/-- The silent map merely indexes a reading. No execution or reachable stuck state is asserted.
    ActualRun includes both finite contracts and strict kernels for every allowed schedule. -/
theorem legal :
    (let r := observed (live_request (fun _ => Part.none) 1)
     letI := r.fld
     ActualRun r.α 0 (familyQ (movingQ 1) 0)) ∧
    (∀ k < 2, Function.Surjective (strictMap ℚ k) ∧
      RingHom.ker (strictMap ℚ k) = strictEqs ℚ k) ∧
    (∃ (D : Cover) (e : Pair), highest D 0 e ∧
      ¬ Comparable D 0 ∧ Comparable (subdivide D e) 0 ∧
      ∃ U V, U ∈ subdivide D e ∧ V ∈ subdivide D e ∧ U ≠ V) :=
  ⟨observedApplication _ 0, fun k _ => strictPresentation _ k,bothNonempty⟩

theorem near :
    (∃ (c u d w : ℚ), locusUnit c u d 0 ≠ 0 ∧ c * (w-u*d) = 0 ∧ w ≠ u*d ∧
      ¬ strictEqs ℚ 0 ≤ RingHom.ker (MvPolynomial.eval ![c,w,c*u,d,0,u]) ∧
      ¬ strictEqs ℚ 1 ≤ RingHom.ker (MvPolynomial.eval ![c*u,d,c,w,0,u])) ∧
    (∀ D z : Small ℚ 5, ¬ FrameAt (Ideal.span {node ℚ}) 4 D z) := by
  refine ⟨⟨0,1,1,0,by norm_num [locusUnit],by norm_num,by norm_num,?_,?_⟩,
    nodeObstruction ℚ⟩
  · intro h
    have m : X 1 - X 5 * X 3 ∈ strictEqs ℚ 0 :=
      Ideal.subset_span (by simp)
    have bad := RingHom.mem_ker.mp (h m)
    norm_num at bad
  intro h
  have m : X 3 - X 5 * X 1 ∈ strictEqs ℚ 1 :=
    Ideal.subset_span (by simp)
  have bad := RingHom.mem_ker.mp (h m)
  norm_num at bad

/-- The exceptional axis and the opposite branch pass together for r = 2. -/
theorem boundary :
    let f := MvPolynomial.eval (![0,1,-1,0] : Fin 4 → ℚ)
    f (denOpen ℚ) = 1 ∧ f (ram ℚ) = 0 ∧
    ∀ k < 2, f (polar ℚ 0 k) = -1 ∧ Test ℚ 0 k ∧
      FrameAt (⊥ : Ideal (Four ℚ)) 4 (ram ℚ) (polar ℚ 0 k) ∧
      R31Image68.StrictChart (⊥ : Ideal (Four ℚ)) 4 (ram ℚ * (1 + polar ℚ 0 k)) ∧
      (∀ n, f (polar ℚ (n+1) k) ≠ -1) := by
  intro f
  refine ⟨by norm_num [f,denOpen,locusUnit],by norm_num [f,ram],?_⟩
  intro k _
  refine ⟨?_,transversal _ _ _,coordinateFrame _ _ _,branchFrame _ _ _,?_⟩
  · by_cases h : k = 0 <;> norm_num [f,polar,opp,h]
  intro n
  by_cases h : k = 0 <;> norm_num [f,polar,opp,h]

/-- A diagnostic requirement on two genuine pivot slots, deliberately stronger
    than validity. Each slot must be the only surviving one in its block. -/
def solo (q : R31Query57.Request) (t : RingP ℚ →+* ℚ)
    (B : List (Rows ℚ q)) (k : ℕ) : Prop :=
  ∃ G, B = [G] ∧ valid q G k t ∧ ¬ valid q G (1-k) t

theorem orderControl (q : R31Query57.Request) :
    let t := MvPolynomial.eval (fun _ : ℕ => (1:ℚ))
    (∃ B, PowerList q B ∧ ∀ k < 2, ∃ G, B = [G] ∧ valid q G k t) ∧
    (∀ k < 2, ∃ B, PowerList q B ∧ solo q t B k) ∧
    ¬ ∃ B, PowerList q B ∧ ∀ k < 2, solo q t B k := by
  intro t
  have ok (G : Rows ℚ q) (h : (1 : Small ℚ (dimQ q+1)) ∈ G) : PowerList q [G] := by
    intro H hH
    obtain rfl := List.mem_singleton.mp hH
    exact ⟨1,h,0,by simp [inc]⟩
  refine ⟨⟨[[1,1]],ok _ (by simp),?_⟩,?_,?_⟩
  · intro k hk
    refine ⟨_,rfl,?_⟩
    interval_cases k <;> simp [R31Refine70.valid,atRow,inc]
  · intro k hk
    interval_cases k
    · exact ⟨[[1,0]],ok _ (by simp),_,rfl,by simp [R31Refine70.valid,atRow,inc],by simp [R31Refine70.valid,atRow,inc]⟩
    exact ⟨[[0,1]],ok _ (by simp),_,rfl,by simp [R31Refine70.valid,atRow,inc],by simp [R31Refine70.valid,atRow,inc]⟩
  rintro ⟨B,_,h⟩
  obtain ⟨G,rfl,_,neg⟩ := h 0 (by decide)
  obtain ⟨H,eq,pos,_⟩ := h 1 (by decide)
  have e : G = H := List.singleton_inj.mp eq
  exact neg (e.symm ▸ pos)

end R31Bridge71
end
