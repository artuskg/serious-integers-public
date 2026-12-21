import R31Frames72Apply
import R31ArrangementControls68
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Apart76.Freeze
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Arrangement68 R31Tail69
open R31Refine70 (repeatP familyQ framesIff)
open R31Image68 (OnRoots OnChildren)
open R31Resolve71 (Elsewhere)
open scoped Classical
open R31Frames72.Apply (SquareCase Witness)
open R31Refine70 (before extra valid Four polar ram strictEqs)
open R31Faces66 (offGrid Singular)

/-- Literal existential endpoint, with the observed field fixed by the request. -/
def Target : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      ¬ SquareCase r.α (ask a) →
      ∃ L S, splitList r.α (ask a) L ∧ Schedule (dimQ (ask a)-1) L S ∧
        ReadyFrames r.α (ask a) (grow (ask a) (startRows (ask a) L) (S.map (packet (ask a)))) L

theorem locked : Target ↔ R31Frames72.Apply.Apart := Iff.rfl

def Consumer : Prop :=
  Target → OnRoots @Elsewhere → OnChildren @Elsewhere →
    R31Seven70.Guarded @R31Incidence71.Supply → solveSpec →
      R31Tail69.Supply ∧ R31Seven70.Bounded ∧ R31Rows69.Need ∧
      R31Plane68.SurfaceInput ∧ R31Plane68.Outside ∧
      SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full

theorem consume (h : Target) (r : OnRoots @Elsewhere) (c : OnChildren @Elsewhere)
    (g : R31Seven70.Guarded @R31Incidence71.Supply) (s : solveSpec) :
    R31Tail69.Supply ∧ R31Seven70.Bounded ∧ R31Rows69.Need ∧
    R31Plane68.SurfaceInput ∧ R31Plane68.Outside ∧
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  ⟨R31Frames72.Apply.reduced.mpr (locked.mp h),
   (R31Frames72.Apply.viaApart (locked.mp h) r c g s).2⟩

/-- Explicit coordinate schedule. Adding an unmarked centre breaks it. -/
def coordQ (s : Request) : Request :=
  (s.1,[],4,([([0,0,1],[(1,1)])],atom 1),0)

theorem concrete (s : Request) :
    let L : List (RingP ℚ) := [X 0,X 0,X 1]
    splitList (0:ℚ) (coordQ s) L ∧ Schedule 3 L [] ∧ ¬ Schedule 3 L [[X 0]] := by
  intro L
  refine ⟨⟨?_,?_⟩,R31Arrangement68.coordinate,?_⟩
  · simp [coordQ,L,R31Atlas59.readP,word_eval,Coeff.eval]
  · intro p hp
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> simp [dimQ,coordQ]
  intro h
  obtain ⟨_,_,_,p,hp,nc,_⟩ := h.1 _ List.mem_cons_self
  obtain rfl := List.mem_singleton.mp hp
  exact nc _ (List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨0,List.mem_range.mpr (by decide),rfl⟩)) rfl

/-- A genuine nonempty schedule for the cubic, with both strict child
pivots on the same prefix. This is a geometric test over an observed field. -/
def chosen (K : Type) [Field K] :=
  Classical.choose (R31Arrangement68.schedule 3 (repeatP K 1))

private theorem geometric {K : Type} [Field K] {α : K} {σ : K →+* ℂ} {src : Request}
    (iso : Isolates (fieldQ src) (σ α)) (n : ℕ) (hn : 0 < n)
    (S : List (List (RingP K))) (hs : Schedule 3 (repeatP K n) S) :
    let q := familyQ src n
    let L := repeatP K n
    let W := tensorRows q (before q n S) (extra K q)
    dimQ q = 4 ∧ 4 ≤ dimQ q ∧ R31Centres67.Actual α q ∧
    Singular (readP α (graphP q)) ∧ ¬ SquareCase α q ∧
    splitList α q L ∧ Schedule 3 L S ∧ S ≠ [] ∧
    ¬ Schedule 3 L [] ∧ ¬ Schedule 3 L (S ++ S) ∧
    ∃ (F : Type) (_ : Field F) (t : RingP K →+* F),
      RingHom.ker t = ideal α [torusEq q] ∧
      ∃ i, ∀ k < 2, valid q W (i*2+k) t ∧
        ∃ J, ImageIdeal α q W (i*2+k,0) J ∧ (1 : RingP K) ∉ J := by
  intro q L W
  have hi : Isolates (fieldQ q) (σ α) := iso
  have hd : dimQ q = 4 := rfl
  obtain ⟨ac,sl,_,sing⟩ := R31Refine70.actualFamily iso n
  have empty : ¬ Schedule 3 L [] := by
    intro h
    obtain ⟨B,hB,_⟩ := R31Refine70.active h
    exact List.not_mem_nil hB
  refine ⟨hd,hd.ge,ac,sing,?_,sl,hs,fun e => empty (e ▸ hs),empty,?_,?_⟩
  · intro h
    have e : degreeP (graphP q) = n+2 := R31Refine70.syntaxDegree src n
    exact (by omega : n+2 ≠ 2) (e.symm.trans h.2.1)
  · intro h
    have nd := h.2.2.1
    have ne : S ≠ [] := fun e => empty (e ▸ hs)
    obtain ⟨b,T,eq⟩ := List.exists_cons_of_ne_nil ne
    rw [eq,List.cons_append,List.map_cons,List.nodup_cons] at nd
    exact nd.1 (List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
  obtain ⟨F,fld,t,ker⟩ := torus_field hi
  have nz := R31Refine70.nzBase hi hd ker
  obtain ⟨i,v,_⟩ := R31Refine70.bareIn hd nz hs
  refine ⟨F,fld,t,ker,i,?_⟩
  intro k hk
  have good : valid q W (i*2+k) t :=
    R31Refine70.joinedValid rfl v (R31Refine70.repairRatio hd nz hk).1
  obtain ⟨J,im,_⟩ := (kernelLaw α q W W).2 (i*2+k,0)
  exact ⟨good,J,im,(R31Refine70.contraction ker (R31Refine70.point ker good) im).1⟩

theorem legal :
    let r := observed (live_request (fun _ => Part.none) 1)
    letI := r.fld
    let q := familyQ (movingQ 1) 1
    let S := chosen r.K
    let L := repeatP r.K 1
    let W := tensorRows q (before q 1 S) (extra r.K q)
    dimQ q = 4 ∧ 4 ≤ dimQ q ∧ R31Centres67.Actual r.α q ∧
    Singular (readP r.α (graphP q)) ∧ ¬ SquareCase r.α q ∧
    splitList r.α q L ∧ Schedule 3 L S ∧ S ≠ [] ∧
    ¬ Schedule 3 L [] ∧ ¬ Schedule 3 L (S ++ S) ∧
    ∃ (F : Type) (_ : Field F) (t : RingP r.K →+* F),
      RingHom.ker t = ideal r.α [torusEq q] ∧
      ∃ i, ∀ k < 2, valid q W (i*2+k) t ∧
        ∃ J, ImageIdeal r.α q W (i*2+k,0) J ∧ (1 : RingP r.K) ∉ J := by
  intro r
  let := r.fld
  let := r.nf
  exact geometric (src := movingQ 1) (σ := r.σ) r.input.isolated 1 (by decide)
    (chosen r.K) (Classical.choose_spec (R31Arrangement68.schedule 3 (repeatP r.K 1)))

private theorem affine {K : Type} [Field K] (a b : K) (j : ℕ) :
    let p : RingP K := C a * X j + C b
    p.totalDegree ≤ 1 ∧ ∀ i ∈ p.vars, i = j := by
  intro p
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans
    (by simp)) (by simp)),?_⟩
  intro i h
  obtain ⟨e,he,hi⟩ := (mem_vars_iff_mem_support _).mp h
  have nz := mem_support_iff.mp he
  have eq : e = Finsupp.single j 1 ∨ e = 0 := by
    by_contra! n
    apply nz
    simp only [p,R31Faces66.cadd,C_apply,X,monomial_mul_monomial,zero_add,
      MvPolynomial.coeff_monomial,ite_eq_right n.1.symm,ite_eq_right n.2.symm]
  rcases eq with rfl|rfl
  · simpa using hi
  simp at hi

private theorem splitThree {K : Type} [Field K] {α : K} {q : Request} (p : K)
    (hd : dimQ q = 3)
    (hg : readP α (graphP q) = (C p * X 0 - 1) * (1 + X 1) + X 2) :
    R31Centres67.Arrangement α q := by
    rw [graphP,shiftP,read_append,read_atom,hd] at hg
    change readP α q.2.2.2.1.1 + X 2 = _ at hg
    refine ⟨[C p * X 0 + C (-1),C 1 * X 1 + C 1],?_,?_⟩
    · rw [add_right_cancel hg]
      rw [List.prod_cons,List.prod_singleton,map_neg,map_one,one_mul,sub_eq_add_neg,
        add_comm (1 : RingP K)]
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact ⟨(affine p (-1) 0).1,fun i hi => by rw [(affine p (-1) 0).2 i hi,hd];decide⟩
    exact ⟨(affine (1:K) 1 1).1,fun i hi => by rw [(affine (1:K) 1 1).2 i hi,hd];decide⟩

/-- Reachable and stuck with the empty partial solver. The only missing
guard here is the dimension cutoff. No positivity of this solver is claimed. -/
theorem boundary :
    let g : Solver := fun _ => Part.none
    let a := seedState offGrid 0
    Away a ∧ (¬ ∃ j, j ∈ execute g (serve service) discriminant a) ∧
    ∃ req : Required g a, Bad req ∧ Split req ∧ dimQ (ask a) = 3 ∧
      ¬ 4 ≤ dimQ (ask a) ∧
      ¬ @SquareCase (observed req).K (observed req).fld (observed req).α (ask a) := by
  intro g a
  obtain ⟨req,aw,all⟩ := R31Faces66.observeOffGrid.2 g 0 (period_pos _)
  let r := observed req
  let := r.fld
  let := r.nf
  let q := ask a
  obtain ⟨hd,hg,bad⟩ := all req
  change dimQ q = 3 at hd
  refine ⟨aw,?_,req,bad,?_,hd,by rw [hd];decide,fun h => ?_⟩
  · rintro ⟨j,hj⟩
    have hn : alone a.1.2.1 = false := req.2.1
    simp only [execute,hn,Bool.cond_false] at hj
    obtain ⟨u,hu,_⟩ := Part.mem_bind_iff.mp hj
    obtain ⟨_,_,hu⟩ := Part.mem_bind_iff.mp hu
    obtain ⟨impossible,_⟩ := hu
    exact impossible
  · let p : r.K := Moving.P
    change readP r.α (graphP q) = (C p * X 0 - 1) * (1 + X 1) + X 2 at hg
    exact splitThree p hd hg
  exact (by decide : (3:ℕ) ≠ 4) (hd.symm.trans h.1)

open R31Frames72.Freeze (atCross)
attribute [local instance] R31Frames72.Freeze.closedPoint

theorem near :
    let M := atCross
    R31Image68.SupportAt ⊥ M (ram ℚ) [X 0,X 1] ∧
    Module.finrank (Four ℚ ⧸ M)
      (R31Image68.rowsAt M {p | p ∈ ([X 0,X 1] : List (Four ℚ))}) = 2 ∧
    (X 0 + X 1 ^ 2 : Four ℚ) ∈ M ∧ (X 0 + X 1 ^ 2 : Four ℚ) ≠ X 0 ∧
    R31Image68.jet M (X 0 + X 1 ^ 2) = R31Image68.jet M (X 0) ∧
    R31Image68.jet M (X 0) ≠ 0 ∧
    ¬ FrameAt (⊥ : Ideal (Four ℚ)) 4 (ram ℚ) (X 0 ^ 2 - 1) ∧
    ∀ k < 2, FrameAt (⊥ : Ideal (Four ℚ)) 4 (ram ℚ) (polar ℚ 1 k) := by
  obtain ⟨_,_,s,f⟩ := R31Frames72.Freeze.legal
  obtain ⟨a,b,c,d,e⟩ := R31Frames72.Freeze.near
  exact ⟨s,f,a,b,c,d,e,fun k _ => R31Refine70.coordinateFrame _ _ _⟩

theorem denominator :
    (∀ a : ℚ, ¬ strictEqs ℚ 0 ≤ RingHom.ker
      (MvPolynomial.eval (![0,-1,1,0,0,a] : Fin 6 → ℚ))) ∧
    strictEqs ℚ 1 ≤ RingHom.ker (MvPolynomial.eval (![0,-1,1,0,0,0] : Fin 6 → ℚ)) ∧
    (∀ a : ℚ, ¬ strictEqs ℚ 1 ≤ RingHom.ker
      (MvPolynomial.eval (![1,0,0,-1,0,a] : Fin 6 → ℚ))) ∧
    strictEqs ℚ 0 ≤ RingHom.ker (MvPolynomial.eval (![1,0,0,-1,0,0] : Fin 6 → ℚ)) := by
  obtain ⟨_,_,bad,good,_⟩ := R31Frames72.Freeze.boundary
  refine ⟨bad,good,?_,?_⟩
  · intro a h
    have m : X 0 - X 2 * X 5 ∈ strictEqs ℚ 1 := Ideal.subset_span (by simp)
    have e := RingHom.mem_ker.mp (h m)
    norm_num at e
  rw [strictEqs,ite_eq_left rfl]
  apply Ideal.span_le.mpr
  intro b hb
  rcases Set.mem_insert_iff.mp hb with rfl|hb
  · simp [RingHom.mem_ker]
  obtain rfl := Set.mem_singleton_iff.mp hb
  simp [RingHom.mem_ker]

#check (consume : Consumer)
end R31Apart76.Freeze
end
