import R31SeedA65
import R31SeedB65
import R31Join65
import R31Lift65

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Nine66
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31General64 (AllFrames FramesOnly)
open R31Transport64 (NineProblem Seed Outside Guard)
open R31Assembly64 (MovingInputs Remaining OtherRequests Assembly ServiceResult)
open R31Join65 (One NineInput AllAt Start Here OtherMoving Roots Children Result)

/-- The sole case split changes only the membership proof. In particular both
branches return a seed on w, even when a construction used a different chart. -/
theorem one (f : Solver) : One f := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  change NineProblem r.α (movingQ 1)
  intro s fit ordered cl w hw hit Q prime sub out guard
  have cover : ∀ n ∈ ([0,14,22,29,46,45,3,15,27] : List ℕ),
      n ∈ ([0,14,22,3,15] : List ℕ) ∨ n ∈ ([29,46,45,27] : List ℕ) := by decide
  rcases cover _ hit with a | b
  · exact R31SeedA65.seedsA f s fit ordered cl w hw a Q prime sub out guard
  · exact R31SeedB65.seedsB f s fit ordered cl w hw b Q prime sub out guard

theorem nine_input : NineInput := fun f _ _ => one f

theorem full : R31Transport64.Full :=
  fun f => R31Transport64.observedNine f (one f)

theorem local_frames (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    LocalProblem r.α (movingQ 1) ∧ FramesOnly r.α (movingQ 1) ∧ Relative r.α (movingQ 1) := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ 1) := r.input
  have loc : LocalProblem r.α (movingQ 1) := full f
  exact ⟨loc,(R31Lift65.local_iff hi).mpr loc,reduce_one (live_request f 1) loc⟩

/-- Only the proof of Required varies. The reading is definitionally the same. -/
theorem at_required (f : Solver) (req : Required f (Start 1)) :
    let r := observed req
    letI := r.fld
    r = observed (live_request f 1) ∧ NineProblem r.α (ask (Start 1)) ∧
      Here req ∧ FramesOnly r.α (ask (Start 1)) ∧ Relative r.α (ask (Start 1)) :=
  ⟨rfl,one f,local_frames f⟩

/-- The field and torus map precede the universal encoding and closure.
The eleven entries and the suffix form one list with one common twist. -/
theorem all_at (f : Solver) : AllAt f := R31Join65.all_at f (one f)

theorem remaining (f : Solver) : Remaining f := R31Join65.remaining f (one f)

theorem moving_inputs : MovingInputs := R31Join65.moving_inputs nine_input

theorem uniform_iff : Uniform ↔ OtherRequests :=
  ⟨fun u f hf hp a _ req => u f hf hp a req,
   R31Assembly64.complete_uniform moving_inputs⟩

theorem frames_iff : AllFrames ↔ OtherRequests :=
  R31Lift65.equivalence.trans uniform_iff

theorem split_iff : AllFrames ↔ OtherMoving ∧ Roots ∧ Children :=
  frames_iff.trans R31Join65.characterize

/-- Keep the complete solver conclusion of the original application. -/
theorem consume (joined : ∀ f : Solver, One f) (o : OtherRequests) (hs : solveSpec) :
    Result ∧ ∃ f : Solver, Partrec f ∧
      (∀ u (P : OAI.NumberTheory.EffectiveVojta.Solvers.Problem) (a : P.K), P.Encoded a u →
        ∃ e C, (e,C) ∈ f u ∧ 0 < C ∧ P.Solved a e C) ∧
      Assembly f ∧ AllAt f ∧ Remaining f ∧
      (let r := observed (live_request f 1)
       letI := r.fld
       LocalProblem r.α (movingQ 1) ∧ Relative r.α (movingQ 1)) ∧
      (∀ a, Required f a → ∃ r ∈ service (ask a), Equations (ask a) r) :=
  R31Join65.apply_original (fun f _ _ => joined f) o hs

theorem apply_original (o : OtherRequests) (hs : solveSpec) :
    Result ∧ ∃ f : Solver, Partrec f ∧
      (∀ u (P : OAI.NumberTheory.EffectiveVojta.Solvers.Problem) (a : P.K), P.Encoded a u →
        ∃ e C, (e,C) ∈ f u ∧ 0 < C ∧ P.Solved a e C) ∧
      Assembly f ∧ AllAt f ∧ Remaining f ∧
      (let r := observed (live_request f 1)
       letI := r.fld
       LocalProblem r.α (movingQ 1) ∧ Relative r.α (movingQ 1)) ∧
      (∀ a, Required f a → ∃ r ∈ service (ask a), Equations (ask a) r) :=
  consume one o hs

theorem apply_reduced (m : OtherMoving) (r : Roots) (c : Children) (hs : solveSpec) :
    Uniform ∧ ServiceResult ∧ Frozen.Statement ∧ SkolemPositivity.Statement :=
  R31Join65.apply_reduced nine_input m r c hs

theorem endpoint (o : OtherRequests) (hs : solveSpec) : SkolemPositivity.Statement :=
  (apply_original o hs).1.2.2.2

/-- A boundary prime and an avoiding seed on the very same pivot. -/
def Collision29 {K : Type} [Field K] (α : K) (q : Request) (s : Spec) : Prop :=
  (7,1) ∈ pivots q s ∧ slot q (7,1) = 29 ∧
  ∃ Q : Ideal (RingP K), Q.IsPrime ∧ ideal α (baseI q s (7,1)) ≤ Q ∧ Outside Q ∧
    Guard Q (slot q (7,1)) ∧ X 5 ∈ Q ∧ X 41 ∈ Q ∧ X 31 ∈ Q ∧
    readP α (boundary q (7,1)) ∈ Q ∧
    ∃ l, Seed α q s (7,1) l ∧ readP α l.1.1 ∉ Q

def Missing45 {K : Type} [Field K] (α : K) (q : Request) (s : Spec) : Prop :=
  (11,1) ∈ pivots q s ∧ slot q (11,1) = 45 ∧
  ∃ Q : Ideal (RingP K), Q.IsPrime ∧ ideal α (baseI q s (11,1)) ≤ Q ∧ Outside Q ∧
    (24 ≤ slot q (11,1) → X (slot q (11,1)-24) ∈ Q) ∧
    X 33 ∉ Q ∧ ¬ Guard Q (slot q (11,1)) ∧
    X 33 + 1 ∈ Q ∧ X 46 ∈ Q ∧ X 47 ∈ Q ∧
    X 33*X 47+C (Moving.P : K)*(1-X 33*X 46)*(1+X 33) ∈ Q

section
open R31SeedB65 R31SeedB65.Chart
variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {α p : K}
  {q : Request} {s : Spec}

theorem collision (d : R31Transport64.Data σ α p q s) (seeds : R31Transport64.Nine α q s) :
    Collision29 α q s := by
  let ρ := MvPolynomial.eval (R31SeedB65.form b0 (0:K) 0 0 0)
  have sol : Sol b0 (fun z => ρ (X z)) :=
    (recover _ 0 0 0 0 (by simp [W,a0,S,pick]) (by intro z _; simp [ρ])).2.2.2.2
  have sub := R31SeedB65.reverse d.hi.isolated d.hd d.ha d.cl ρ sol 1
    (by norm_num [W,a0,pick,I,ii,ρ,R31SeedB65.form,fa,fac,zz,R31SeedB65.R])
  have hw : V b0 ∈ pivots q s := (width d.hi.isolated d.hd d.ha b0).2.1
  have eq : slot q (V b0) = 29 := (width d.hi.isolated d.hd d.ha b0).2.2.2
  have out : Outside (RingHom.ker ρ) := by
    norm_num [Outside,RingHom.mem_ker,ρ,R31SeedB65.form,fa,fac,zz,H,Z,pick]
  have hz : X 5 ∈ RingHom.ker ρ := by
    norm_num [RingHom.mem_ker,ρ,R31SeedB65.form,fa,fac,zz,R31SeedB65.R,pick]
  have gd : Guard (RingHom.ker ρ) (slot q (V b0)) := by
    rw [eq]
    exact ⟨fun _ => hz,fun h => by omega⟩
  have hit := seeds _ hw (by rw [eq]; decide) _ (RingHom.ker_isPrime ρ) sub out gd
  refine ⟨hw,eq,_,RingHom.ker_isPrime ρ,sub,out,gd,hz,?_,?_,?_,hit⟩
  · norm_num [RingHom.mem_ker,ρ,R31SeedB65.form,fa,fac,zz,R31SeedB65.R,pick]
  · norm_num [RingHom.mem_ker,ρ,R31SeedB65.form,fa,fac,zz,Z,pick]
  · change ρ (readP α (boundary q (V b0))) = 0
    rw [boundary_value d.hi.isolated d.hd d.ha d.hl d.hg ρ sol,bnd]
    norm_num [I,ii,ρ,ei,R31SeedB65.form,fa,fac,zz,R31SeedB65.R,pick]

theorem missing (d : R31Transport64.Data σ α p q s) : Missing45 α q s := by
  let ρ := MvPolynomial.eval (R31SeedB65.form rc (-1:K) 0 0 0)
  have sol : Sol rc (fun z => ρ (X z)) :=
    (recover _ (-1) 0 0 0 (by simp [W,a0,S,pick]) (by intro z _; simp [ρ])).2.2.2.2
  have sub := R31SeedB65.reverse d.hi.isolated d.hd d.ha d.cl ρ sol 1
    (by norm_num [W,a0,pick,I,J,ii,jj,ρ,R31SeedB65.form,fa,fac,zz,R31SeedB65.R,Y])
  have hw : V rc ∈ pivots q s := (width d.hi.isolated d.hd d.ha rc).2.1
  have eq : slot q (11,1) = 45 := (width d.hi.isolated d.hd d.ha rc).2.2.2
  have a : ρ (X 33) = -1 := by norm_num [ρ,R31SeedB65.form,fa,fac,zz,R31SeedB65.R,pick]
  have b : ρ (X 46) = 0 := by norm_num [ρ,R31SeedB65.form,fa,fac,zz,Y,pick]
  have c : ρ (X 47) = 0 := by norm_num [ρ,R31SeedB65.form,fa,fac,zz,Z,pick]
  have ne : X 33 ∉ RingHom.ker ρ := by rw [RingHom.mem_ker,a]; simp
  refine ⟨hw,eq,_,RingHom.ker_isPrime ρ,sub,?_⟩
  rw [eq]
  refine ⟨?_,?_,ne,fun gd => ne (gd.2 (by decide)),?_,RingHom.mem_ker.mpr b,
    RingHom.mem_ker.mpr c,?_⟩
  · norm_num [Outside,RingHom.mem_ker,ρ,R31SeedB65.form,fa,fac,zz,H,Z,pick]
  · intro _
    norm_num [RingHom.mem_ker,ρ,R31SeedB65.form,fa,fac,zz,R31SeedB65.R,pick]
  · rw [RingHom.mem_ker,map_add,map_one,a,neg_add_cancel]
  · rw [RingHom.mem_ker,map_add,map_mul,map_mul,map_add,map_one,a,c,
      add_neg_cancel,mul_zero,mul_zero,add_zero]
end

theorem trials :
  ∀ f : Solver, let r := observed (live_request f 1)
    letI := r.fld
    let q := movingQ 1
    (∃ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) ∧
      s.1.1.map (readP r.α) = aux12 (X 0) (X 1) (X 2) ∧ Closure r.α q s ∧
      Collision29 r.α q s ∧ Missing45 r.α q s) ∧
    (∀ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) →
      s.1.1.map (readP r.α) = aux12 (X 0) (X 1) (X 2) → Closure r.α q s →
      Collision29 r.α q s ∧ Missing45 r.α q s) := by
  intro f
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  let q := movingQ 1
  have hi : InputData r.σ r.α (movingQ 1) := r.input
  have hd := (moving_rank hi).1
  obtain ⟨hl,hg,_⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hg
  have both (s : Spec) (fit : ∀ z ∈ s.1.1, Fits (dimQ q+1) z)
      (ord : s.1.1.map (readP r.α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure r.α q s) :
      Collision29 r.α q s ∧ Missing45 r.α q s := by
    have d : R31Transport64.Data r.σ r.α (Moving.P : r.K) q s := ⟨hi,hd,ord,cl,hl,hg⟩
    exact ⟨collision d (one f s fit ord cl),missing d⟩
  obtain ⟨h,fit,enc,e,cl⟩ := one_encoding hi (movingH r.K q)
  obtain ⟨_,order,_⟩ := moving_span hi.isolated hd
  let s : Spec := ((h,e),[],0)
  exact ⟨⟨s,fit,enc.trans order,cl,both s fit (enc.trans order) cl⟩,both⟩

theorem two : R31Join65.Controls := R31Join65.controls

/-- The joint statement includes the direct local and assembled routes.
The external solver is only used after supplying the other requests. -/
theorem combined :
    let localAt := fun f : Solver =>
      let r := observed (live_request f 1)
      letI := r.fld
      LocalProblem r.α (movingQ 1) ∧ FramesOnly r.α (movingQ 1) ∧ Relative r.α (movingQ 1)
    let reuse := ∀ (f : Solver) (req : Required f (Start 1)),
      let r := observed req
      letI := r.fld
      r = observed (live_request f 1) ∧ NineProblem r.α (ask (Start 1)) ∧
        Here req ∧ FramesOnly r.α (ask (Start 1)) ∧ Relative r.α (ask (Start 1))
    let outcome := Result ∧ ∃ f : Solver, Partrec f ∧
        (∀ u (P : OAI.NumberTheory.EffectiveVojta.Solvers.Problem) (a : P.K), P.Encoded a u →
          ∃ e C, (e,C) ∈ f u ∧ 0 < C ∧ P.Solved a e C) ∧
        Assembly f ∧ AllAt f ∧ Remaining f ∧
        (let r := observed (live_request f 1)
         letI := r.fld
         LocalProblem r.α (movingQ 1) ∧ Relative r.α (movingQ 1)) ∧
        (∀ a, Required f a → ∃ r ∈ service (ask a), Equations (ask a) r)
    let tests :=
      ∀ f : Solver, let r := observed (live_request f 1)
        letI := r.fld
        let q := movingQ 1
        (∃ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) ∧
          s.1.1.map (readP r.α) = aux12 (X 0) (X 1) (X 2) ∧ Closure r.α q s ∧
          Collision29 r.α q s ∧ Missing45 r.α q s) ∧
        (∀ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) →
          s.1.1.map (readP r.α) = aux12 (X 0) (X 1) (X 2) → Closure r.α q s →
          Collision29 r.α q s ∧ Missing45 r.α q s)
    (∀ f : Solver, One f) ∧ NineInput ∧ R31Transport64.Full ∧
    (∀ f : Solver, localAt f) ∧ reuse ∧
    (∀ f : Solver, AllAt f) ∧ (∀ f : Solver, Remaining f) ∧ MovingInputs ∧
    (Uniform ↔ OtherRequests) ∧ (AllFrames ↔ OtherRequests) ∧
    (AllFrames ↔ OtherMoving ∧ Roots ∧ Children) ∧
    (OtherRequests → solveSpec → outcome) ∧
    (OtherMoving → Roots → Children → solveSpec → Result) ∧
    (OtherRequests → solveSpec → SkolemPositivity.Statement) ∧
    tests ∧ R31Join65.Controls ∧ ((∀ f : Solver, One f) → OtherRequests → solveSpec → outcome) :=
  ⟨one,nine_input,full,local_frames,at_required,all_at,remaining,moving_inputs,
   uniform_iff,frames_iff,split_iff,apply_original,apply_reduced,endpoint,trials,two,consume⟩

end R31Nine66
end
