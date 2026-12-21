import R31SeedB65Freeze
import R31SeedB65
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31SeedB65Driver
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63
open R31SeedB65 R31SeedB65.Chart R31SeedB65Freeze
open R31Transport64 (Guard Outside NineProblem Seed observedNine)
variable {K : Type} [Field K] {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec}

theorem exactTarget : Target := R31SeedB65.seedsB

theorem joined (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    letI := r.nf
    Scope r.α (movingQ 1) [0,14,22,3,15] → NineProblem r.α (movingQ 1) := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  intro _ other s fit ha cl w hw hw'
  have a := other s fit ha cl w hw
  have b := exactTarget f s fit ha cl w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw'
  rcases hw' with h|h|h|h|h|h|h|h|h
  · exact a (by rw [h];decide)
  · exact a (by rw [h];decide)
  · exact a (by rw [h];decide)
  · exact b (by rw [h];decide)
  · exact b (by rw [h];decide)
  · exact b (by rw [h];decide)
  · exact a (by rw [h];decide)
  · exact a (by rw [h];decide)
  · exact b (by rw [h];decide)

theorem consume : ConsumerB := by
  intro f r h
  exact observedNine f (joined f h)

theorem applyMoving (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    letI := r.nf
    Scope r.α (movingQ 1) [0,14,22,3,15] →
      LocalProblem r.α (movingQ 1) ∧ Relative r.α (movingQ 1) := by
  intro r other
  have loc := consume f other
  exact ⟨loc,reduce_one (live_request f 1) loc⟩

theorem crossing [NumberField K] (h : R31Transport64.Data σ α p q s)
    (fit : ∀ z ∈ s.1.1, Fits (dimQ q+1) z)
    (done : Scope α q [29,46,45,27]) : Legal α q := by
  let w := V b0
  let r := MvPolynomial.eval (form b0 (0:K) 0 0 0)
  have sol : Sol b0 (fun z => r (X z)) :=
    (recover _ 0 0 0 0 (by simp [W,a0,S,pick]) (by intro z _;simp [r])).2.2.2.2
  have sub := R31SeedB65.reverse h.hi.isolated h.hd h.ha h.cl r sol 1
    (by norm_num [W,a0,pick,I,ii,r,R31SeedB65.form,fa,fac,zz,R31SeedB65.R])
  have hw : w ∈ pivots q s := (width h.hi.isolated h.hd h.ha b0).2.1
  have ew : slot q w = 29 := (width h.hi.isolated h.hd h.ha b0).2.2.2
  have out : Outside (RingHom.ker r) := by
    norm_num [Outside,RingHom.mem_ker,r,R31SeedB65.form,fa,fac,zz,H,Z,pick]
  have gd : Guard (RingHom.ker r) (slot q w) := by
    rw [ew]
    refine ⟨fun _ => ?_,fun h => by omega⟩
    norm_num [RingHom.mem_ker,r,R31SeedB65.form,fa,fac,zz,R31SeedB65.R,pick]
  obtain ⟨l,sd,hn⟩ := done s fit h.ha h.cl w hw (by rw [ew];decide) _ (RingHom.ker_isPrime _) sub out gd
  refine ⟨s,fit,h.ha,h.cl,w,hw,ew,_,RingHom.ker_isPrime r,sub,out,gd,?_,?_,l,sd,hn,?_⟩
  · norm_num [RingHom.mem_ker,r,R31SeedB65.form,fa,fac,zz,R31SeedB65.R,pick]
  · norm_num [RingHom.mem_ker,r,R31SeedB65.form,fa,fac,zz,Z,pick]
  · rw [RingHom.mem_ker,show w = _ from rfl,boundary_value h.hi.isolated h.hd h.ha h.hl h.hg r sol,bnd]
    norm_num [I,ii,r,ei,R31SeedB65.form,fa,fac,zz,R31SeedB65.R,pick]

theorem weakened [NumberField K] (h : R31Transport64.Data σ α p q s)
    (fit : ∀ z ∈ s.1.1, Fits (dimQ q+1) z) (p0 : K) :
  ∃ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) ∧
    s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2) ∧ Closure α q s ∧
    ∃ w ∈ pivots q s, slot q w = 45 ∧
    ∃ Q : Ideal (RingP K), Q.IsPrime ∧ ideal α (baseI q s w) ≤ Q ∧ Outside Q ∧
      (24 ≤ slot q w → X (slot q w-24) ∈ Q) ∧ ¬ Guard Q (slot q w) ∧
      X 33 + 1 ∈ Q ∧ X 46 ∈ Q ∧ X 47 ∈ Q ∧
      (X 33*X 47+C p0*(1-X 33*X 46)*(1+X 33)) ∈ Q := by
  let w := V rc
  let r := MvPolynomial.eval (form rc (-1:K) 0 0 0)
  have sol : Sol rc (fun z => r (X z)) :=
    (recover _ (-1) 0 0 0 (by simp [W,a0,S,pick]) (by intro z _;simp [r])).2.2.2.2
  have sub := R31SeedB65.reverse h.hi.isolated h.hd h.ha h.cl r sol 1
    (by norm_num [W,a0,pick,I,J,ii,jj,r,R31SeedB65.form,fa,fac,zz,R31SeedB65.R,Y])
  have hw : w ∈ pivots q s := (width h.hi.isolated h.hd h.ha rc).2.1
  have ew : slot q w = 45 := (width h.hi.isolated h.hd h.ha rc).2.2.2
  refine ⟨s,fit,h.ha,h.cl,w,hw,ew,_,RingHom.ker_isPrime r,sub,?_⟩
  rw [ew]
  have hi : r (X 33) = -1 := by norm_num [r,R31SeedB65.form,fa,fac,zz,R31SeedB65.R,pick]
  have hj : r (X 46) = 0 := by norm_num [r,R31SeedB65.form,fa,fac,zz,Y,pick]
  have hk : r (X 47) = 0 := by norm_num [r,R31SeedB65.form,fa,fac,zz,Z,pick]
  refine ⟨?_,?_,?_,?_,RingHom.mem_ker.mpr hj,RingHom.mem_ker.mpr hk,?_⟩
  · norm_num [Outside,RingHom.mem_ker,r,R31SeedB65.form,fa,fac,zz,H,Z,pick]
  · intro _
    norm_num [RingHom.mem_ker,r,R31SeedB65.form,fa,fac,zz,R31SeedB65.R,pick]
  · intro gd
    have he : r (X 33) = 0 := RingHom.mem_ker.mp (gd.2 (by decide))
    simp [hi] at he
  · rw [RingHom.mem_ker,map_add,map_one,hi,neg_add_cancel]
  · rw [RingHom.mem_ker,map_add,map_mul,map_mul,map_add,map_one,hi,hk,
      add_neg_cancel,mul_zero,mul_zero,add_zero]


theorem controlAt [NumberField K] (hi : InputData σ α (movingQ 1))
    (done : Scope α (movingQ 1) [29,46,45,27]) :
    Legal α (movingQ 1) ∧ Miss α (movingQ 1) := by
  let q := movingQ 1
  have hd := (moving_rank hi).1
  obtain ⟨hl,hg,_⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hg
  obtain ⟨z,fit,eq,e,cl⟩ := one_encoding hi (movingH K q)
  let s : Spec := ((z,e),[],0)
  obtain ⟨_,hm,_⟩ := moving_span hi.isolated hd
  have h : R31Transport64.Data σ α (Moving.P : K) q s :=
    ⟨hi,hd,eq.trans hm,cl,hl,hg⟩
  exact ⟨crossing h fit done,weakened h fit (Moving.P : K)⟩

theorem controls : Checks := by
  intro f
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  exact controlAt (σ := r.σ) r.input (exactTarget f)
end R31SeedB65Driver
