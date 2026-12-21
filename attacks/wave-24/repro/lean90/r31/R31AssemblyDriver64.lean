import R31Assembly64
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Assembly64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Corner63 (Omit OrderedSite Shape)
open R31Pivots63 (V Mode Made)
variable {K F : Type} [Field K] [Field F] {α p : K} {σ : K →+* ℂ}
  {q : Request} {s : Spec} {τ : RingP K →+* F} {v : Pivot} {l : Site} {i : Patch F}

/-- This driver uses one positive solver and keeps e and C in the same return. -/
theorem full_application (hm : MovingInputs) (ho : OtherRequests) (hs : solveSpec) :
    R31Glue63.Uniform ∧ ServiceResult ∧ Frozen.Statement ∧ SkolemPositivity.Statement ∧
    ∃ f : Solver, Partrec f ∧
      (∀ u (P : OAI.NumberTheory.EffectiveVojta.Solvers.Problem) (a : P.K), P.Encoded a u →
        ∃ e C, (e,C) ∈ f u ∧ 0 < C ∧ P.Solved a e C) ∧
      Assembly f ∧
      (let r := observed (live_request f 1)
       letI := r.fld
       LocalProblem r.α (movingQ 1) ∧ Relative r.α (movingQ 1)) ∧
      (∀ a, Required f a → ∃ r ∈ service (ask a), Equations (ask a) r) := by
  obtain ⟨mov,_,endpoint⟩ := target
  obtain ⟨un,sel,fr,st⟩ := endpoint hm ho hs
  obtain ⟨f,hf,hp,app⟩ := R31Resolve60.at_solver (R31Glue63.construct un) hs
  exact ⟨un,sel,fr,st,f,hf,hp,(mov f).1,(mov f).2 (hm f hf hp),app⟩

/-- Check the existential branch independently of the universal projection. -/
theorem instance_check (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    let q := movingQ 1
    ∃ (F : Type) (_ : Field F) (τ : RingP r.K →+* F) (h e : Polys),
      RingHom.ker τ = ideal r.α [torusEq q] ∧
      (∀ z ∈ h, Fits (dimQ q+1) z) ∧ h.map (readP r.α) = (movingH r.K q).map inc ∧
      Closure r.α q ((h,e),[],0) ∧
      ∃ t : Family τ r.α q ((h,e),[],0) (Moving.P : r.K),
        Worked t ∧ (∀ k, RingHom.ker (t k).chart.ρ = RingHom.ker (t k).src.ρ) ∧
        (Rest r.α q ((h,e),[],0) → Relative r.α q) := by
  let r := observed (live_request f 1)
  let := r.fld
  obtain ⟨F,k,τ,ht,_,_,_,⟨h,fit,enc,e,cl,j,red⟩,_⟩ := assemble f
  let := k
  obtain ⟨t,ok⟩ := j.2.2.2.2
  exact ⟨F,k,τ,h,e,ht,fit,enc,cl,t,ok,fun b => (t b).chart.kernel.trans (t b).ker.symm,
    fun rest => (red rest).2.1⟩

/-- Every requested compatibility projection is checked on the same arbitrary mixed list. -/
theorem six_checks [NumberField K] (hi : InputData σ α q)
    (kt : RingHom.ker τ = ideal α [torusEq q])
    (fit : ∀ z ∈ s.1.1, Fits (dimQ q+1) z) (cl : Closure α q s)
    (L : List (Patch F)) (h : ∀ i ∈ L, ∃ v l, Nonempty (Chart τ α q s v l i))
    (x : Patch F) (hx : x ∈ L) (y : Patch F) (hy : y ∈ L) :
    let T := reg τ (dimQ q+1)
    x.u ∈ T ∧ x.h ∈ T ∧ x.δ⁻¹ ∈ away T x.h ∧
    x.u / y.u ∈ y.R ∧ tag x y ∈ y.R ∧ y.δ / x.δ ∈ away y.R (tag x y) := by
  have c := (mixed_common hi kt fit cl L h).1
  exact ⟨c.tu x hx,c.th x hx,c.tor x hx,c.coord x hx y hy,c.reg x hx y hy,c.overlap x hx y hy⟩

theorem degree_control (h : i.d = degreeP l.1.1) :
    ¬ Nonempty (Chart τ α q s v l (padPatch i 0)) :=
  too_short 0 (by rw [h,Nat.add_zero])

theorem live_controls : Trials ∧ (∀ f : Solver, Assembly f) := ⟨target.2.1,fun f => (target.1 f).1⟩
end R31Assembly64
end



set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.maxSteps 5000000
set_option pp.deepTerms true
#check @R31Assembly64.preserve
#print R31Assembly64.preserve
#print axioms R31Assembly64.preserve
#check @R31Assembly64.too_short
#print R31Assembly64.too_short
#print axioms R31Assembly64.too_short
#check @R31Assembly64.upgrade
#print R31Assembly64.upgrade
#print axioms R31Assembly64.upgrade
#check @R31Assembly64.side_prime
#print R31Assembly64.side_prime
#print axioms R31Assembly64.side_prime
#check @R31Assembly64.isolated_mode
#print R31Assembly64.isolated_mode
#print axioms R31Assembly64.isolated_mode
#check @R31Assembly64.side_present
#print R31Assembly64.side_present
#print axioms R31Assembly64.side_present
#check @R31Assembly64.side_entry
#print R31Assembly64.side_entry
#print axioms R31Assembly64.side_entry
#check @R31Assembly64.side_choice
#print R31Assembly64.side_choice
#print axioms R31Assembly64.side_choice
#check @R31Assembly64.mixed_common
#print R31Assembly64.mixed_common
#print axioms R31Assembly64.mixed_common
#check @R31Assembly64.actual_corner
#print R31Assembly64.actual_corner
#print axioms R31Assembly64.actual_corner
#check @R31Assembly64.omissions
#print R31Assembly64.omissions
#print axioms R31Assembly64.omissions
#check @R31Assembly64.choose_key
#print R31Assembly64.choose_key
#print axioms R31Assembly64.choose_key
#check @R31Assembly64.source_avoid
#print R31Assembly64.source_avoid
#print axioms R31Assembly64.source_avoid
#check @R31Assembly64.join
#print R31Assembly64.join
#print axioms R31Assembly64.join
#check @R31Assembly64.extend
#print R31Assembly64.extend
#print axioms R31Assembly64.extend
#check @R31Assembly64.on_encoding
#print R31Assembly64.on_encoding
#print axioms R31Assembly64.on_encoding
#check @R31Assembly64.assemble
#print R31Assembly64.assemble
#print axioms R31Assembly64.assemble
#check @R31Assembly64.moving
#print R31Assembly64.moving
#print axioms R31Assembly64.moving
#check @R31Assembly64.trials
#print R31Assembly64.trials
#print axioms R31Assembly64.trials
#check @R31Assembly64.complete_uniform
#print R31Assembly64.complete_uniform
#print axioms R31Assembly64.complete_uniform
#check @R31Assembly64.consume
#print R31Assembly64.consume
#print axioms R31Assembly64.consume
#check @R31Assembly64.target
#print R31Assembly64.target
#print axioms R31Assembly64.target
#check @R31Assembly64.full_application
#print R31Assembly64.full_application
#print axioms R31Assembly64.full_application
#check @R31Assembly64.instance_check
#print R31Assembly64.instance_check
#print axioms R31Assembly64.instance_check
#check @R31Assembly64.six_checks
#print R31Assembly64.six_checks
#print axioms R31Assembly64.six_checks
#check @R31Assembly64.degree_control
#print R31Assembly64.degree_control
#print axioms R31Assembly64.degree_control
#check @R31Assembly64.live_controls
#print R31Assembly64.live_controls
#print axioms R31Assembly64.live_controls
#check @R31Assembly64.Assembly
#print R31Assembly64.Assembly
#print axioms R31Assembly64.Assembly
#check @R31Assembly64.Entry
#print R31Assembly64.Entry
#print axioms R31Assembly64.Entry
#check @R31Assembly64.Entry.mk
#print R31Assembly64.Entry.mk
#print axioms R31Assembly64.Entry.mk
#check @R31Assembly64.Rest
#print R31Assembly64.Rest
#print axioms R31Assembly64.Rest
#check @R31Assembly64.Joined
#print R31Assembly64.Joined
#print axioms R31Assembly64.Joined
#check @R31Assembly64.AtEncoding
#print R31Assembly64.AtEncoding
#print axioms R31Assembly64.AtEncoding
#check @R31Assembly64.Worked
#print R31Assembly64.Worked
#print axioms R31Assembly64.Worked
#check @R31Assembly64.Trials
#print R31Assembly64.Trials
#print axioms R31Assembly64.Trials
#check @R31Assembly64.Remaining
#print R31Assembly64.Remaining
#print axioms R31Assembly64.Remaining
#check @R31Assembly64.OtherRequests
#print R31Assembly64.OtherRequests
#print axioms R31Assembly64.OtherRequests
#check @R31Assembly64.MovingInputs
#print R31Assembly64.MovingInputs
#print axioms R31Assembly64.MovingInputs
#check @R31Assembly64.Consumer
#print R31Assembly64.Consumer
#print axioms R31Assembly64.Consumer
#check @R31Assembly64.Target
#print R31Assembly64.Target
#print axioms R31Assembly64.Target
#check @R31Assembly64.ServiceResult
#print R31Assembly64.ServiceResult
#print axioms R31Assembly64.ServiceResult
#check @R31Assembly64.Essential
#print R31Assembly64.Essential
#print axioms R31Assembly64.Essential
#check @R31Assembly64.CornerPrime
#print R31Assembly64.CornerPrime
#print axioms R31Assembly64.CornerPrime
#check @R31Assembly64.MovingResult
#print R31Assembly64.MovingResult
#print axioms R31Assembly64.MovingResult
#check @R31Assembly64.Origin
#print R31Assembly64.Origin
#print axioms R31Assembly64.Origin
#check @R31Assembly64.Common
#print R31Assembly64.Common
#print axioms R31Assembly64.Common
#check @R31Glue63.reduce_one
#print R31Glue63.reduce_one
#print axioms R31Glue63.reduce_one
#check @R31Glue63.Uniform
#print R31Glue63.Uniform
#print axioms R31Glue63.Uniform
#check @R31Glue63.selected
#print R31Glue63.selected
#print axioms R31Glue63.selected
#check @R31Glue63.strict
#print R31Glue63.strict
#print axioms R31Glue63.strict
#check @R31Glue63.endpoint
#print R31Glue63.endpoint
#print axioms R31Glue63.endpoint
#check @R31Recipes58.primeGuard
#print R31Recipes58.primeGuard
#print axioms R31Recipes58.primeGuard
#check @R31Walk57.Positive
#print R31Walk57.Positive
#print axioms R31Walk57.Positive
#check @OAI.NumberTheory.EffectiveVojta.Solvers.solveSpec
#print OAI.NumberTheory.EffectiveVojta.Solvers.solveSpec
#print axioms OAI.NumberTheory.EffectiveVojta.Solvers.solveSpec
#check @Frozen.Statement
#print Frozen.Statement
#print axioms Frozen.Statement
#check @SkolemPositivity.Statement
#print SkolemPositivity.Statement
#print axioms SkolemPositivity.Statement

#check @R31Assembly64.least_padding
#print R31Assembly64.least_padding
#print axioms R31Assembly64.least_padding
#check @R31Assembly64.word_degree
#print R31Assembly64.word_degree
#print axioms R31Assembly64.word_degree
#check @R31Assembly64.raw_made
#print R31Assembly64.raw_made
#print axioms R31Assembly64.raw_made

open Lean
run_cmd do
  let env ← getEnv
  let mods : List Name := [`SkolemPositivity, `Persistence, `Frozen, `EVDefinitions, `EVInterface, `R31Effective, `R31Expand56, `R31Plane56, `R31Bounds56, `R31Graph57, `R31Producer57, `R31Relations57, `R31Places57, `R31Gaps57, `R31Finite57, `R31Pullback57, `R31Successors57, `R31Walk57, `R31Roots57, `R31Disc57, `R31Query57, `R31Target57, `R31Recipes58, `R31Realize58, `R31Atlas59, `R31Model59, `R31Packet59, `R31Resolve60, `R31Proj60, `R31Lines60, `R31Application60, `R31Differentials61, `R31Dim62, `R31Finsect62, `R31Construct62, `R31CornerJoin63, `R31Corner63, `R31Pivots63, `R31Glue63, `R31AssemblySpec64, `R31Assembly64, `R31AssemblyDriver64]
  let allow : List Name := [`propext,`Classical.choice,`Quot.sound]
  IO.println s!"ALLOWED_AXIOMS={allow}"
  let mut count := 0
  let mut bad := #[]
  let mut decls : NameMap (Array Name) := {}
  for (n,_) in env.constants do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.header.mainModule
    if mods.contains m then
      decls := decls.insert m ((decls.find? m).getD #[] |>.push n)
  for m in mods do
    let names := ((decls.find? m).getD #[]).qsort Name.lt
    unless names.size > 0 do throwError "missing module {m}"
    let mut all : NameSet := {}
    let mut errors := 0
    for n in names do
      let axs ← collectAxioms n
      let denied := axs.filter fun ax => !allow.contains ax
      for ax in axs do all := all.insert ax
      if !denied.isEmpty then
        bad := bad.push n
        errors := errors+1
      IO.println s!"DECL\t{m}\t{n}\t{axs}\t{denied}"
    count := count + names.size
    IO.println s!"MODULE {m} DECLS={names.size} AXIOMS={all.toArray.qsort Name.lt} BAD_AXIOMS={errors}"
  IO.println s!"TOTAL DECLS={count} BAD_AXIOMS={bad}"
  unless bad == #[`SkolemPositivity.statement] do throwError "unexpected bad axiom set"
