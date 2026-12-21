import Refine70Freeze02
import R31Refine70
import R31RefineAtlas70
import R31RefineFrame70
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Refine70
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
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ}
  {q : R31Query57.Request} {H G : Rows K q} {τ : RingP K →+* F}

open R31Faces66 (Power Singular Dep wt)
open scoped Classical

theorem legal : R31Refine70.Legal :=
  ⟨⟨0,1,-1,0,by norm_num [locusUnit,opp]⟩,fun _ => R31Arrangement68.schedule _ _⟩

theorem near : R31Refine70.Near :=
  ⟨⟨0,1,1,0,by norm_num⟩,nodeObstruction _ _ _⟩

theorem onlyZero {j : ℕ} (h : j ∈ (linP K).vars) : j = 0 := by
  obtain ⟨e,hm,hj⟩ := (mem_vars_iff_mem_support _).mp h
  have ne : (linP K).coeff e ≠ 0 := mem_support_iff.mp hm
  have supp : e = Finsupp.single 0 1 ∨ e = 0 := by
    by_contra! bad
    apply ne
    rw [linP,MvPolynomial.coeff_sub,show (1 : RingP K) = monomial 0 1 by rw [← C_apply,map_one]]
    simp only [X,MvPolynomial.coeff_monomial,ite_eq_right bad.1.symm,ite_eq_right bad.2.symm,sub_self]
  rcases supp with rfl|rfl
  · simpa using hj
  simp at hj

theorem onlyP {n j : ℕ} (h : j ∈ ((linP K)^n).vars) : j = 0 := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [pow_succ] at h
    exact (Finset.mem_union.mp (vars_mul _ _ h)).elim ih onlyZero

theorem singularPower (K : Type) [Field K] (n : ℕ) :
    Singular (linP K ^ (n+2) + X 3) := by
  let p := (linP K)^(n+2)
  let g := p + X 3
  let w := fun j : ℕ => if j = 0 then (0:ℤ) else 1
  let z := Finsupp.single (3:ℕ) (1:ℕ)
  have sw (e : Power) (he : e ∈ p.support) : wt w e = 0 := by
    unfold wt Finsupp.sum
    apply Finset.sum_eq_zero
    intro j hj
    have h : j ∈ p.vars := (mem_vars_iff_mem_support j).mpr ⟨e,he,hj⟩
    have ej := onlyP (K := K) (n := n+2) h
    simp [ej,w]
  have wz : wt w z = 1 := by simp [wt,w,z]
  have eq (e : Power) (h : e ≠ z) : g.coeff e = p.coeff e := by
    simp [g,X,MvPolynomial.coeff_monomial,show Finsupp.single (3:ℕ) (1:ℕ) ≠ e from h.symm]
  have agree (e : Power) (h : e ∈ p.support) : g.coeff e = p.coeff e :=
    eq _ (fun r => by have := sw e h; rw [r,wz] at this;contradiction)
  have ne : p ≠ 0 := by
    apply pow_ne_zero
    intro hz
    have t := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:K))) hz
    simp [linP] at t
  have non : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using ne)
  refine ⟨w,0,p.support,non,?_,?_,sw,K,inferInstance,RingHom.id K,fun _ => 1,fun _ => one_ne_zero,?_⟩
  · intro e he
    apply mem_support_iff.mpr
    rw [show linP K ^ (n+2) + X 3 = g from rfl,agree e he]
    exact mem_support_iff.mp he
  · intro e he
    by_cases h : e = z
    · rw [h,wz];norm_num
    have m : e ∈ p.support := mem_support_iff.mpr ((eq e h) ▸ (show g.coeff e ≠ 0 from
      mem_support_iff.mp he))
    exact ⟨(sw e m).ge,fun _ => m⟩
  let t := MvPolynomial.eval (fun _ : ℕ => (1:K))
  have val (e : Power) (h : e ∈ p.support) :
      (RingHom.id K) (g.coeff e) * e.prod (fun _ m => (1:K)^m) =
        t (monomial e (p.coeff e)) := by
    rw [agree e h,monomial_eq,map_mul,Finsupp.prod,Finsupp.prod,map_prod]
    simp [t]
  change Dep p.support (fun e => (RingHom.id K) (g.coeff e) * e.prod (fun _ m => (1:K)^m))
  constructor
  · rw [Finset.sum_congr (s₂ := p.support) rfl val,← map_sum,← p.as_sum]
    simp [t,p,linP]
  intro j
  have vanish : t (X j * pderiv j p) = 0 := by
    have x : t (linP K) = 0 := by simp [t,linP]
    rw [show p = linP K^n * linP K * linP K by rw [← pow_succ,← pow_succ],
      pderiv_mul,pderiv_mul]
    simp [x]
  rw [p.as_sum,map_sum,Finset.mul_sum,map_sum] at vanish
  refine Eq.trans (Finset.sum_congr rfl ?_) vanish
  intro e he
  dsimp only
  rw [val _ he,X_mul_pderiv_monomial,map_nsmul,nsmul_eq_mul,mul_comm]

def familyQ (source : R31Query57.Request) (n : ℕ) : R31Query57.Request :=
  (source.1,[],4,(power (fieldQ source) (subP (atom 0) unitP) (n+2),atom 1),0)

theorem syntaxDegree (source : R31Query57.Request) (n : ℕ) :
    degreeP (graphP (familyQ source n)) = n+2 := by
  let c := fieldQ source
  let y := subP (atom 0) unitP
  have words (r : ℕ) : (∀ w ∈ power c y r, w.1.length ≤ r) ∧
      ∃ w ∈ power c y r, w.1.length = r := by
    induction r with
    | zero =>
      change (∀ w ∈ unitP, w.1.length ≤ 0) ∧ ∃ w ∈ unitP, w.1.length = 0
      simp [unitP]
    | succ r ih =>
      change (∀ w ∈ mulP c y (power c y r), w.1.length ≤ r+1) ∧
        ∃ w ∈ mulP c y (power c y r), w.1.length = r+1
      constructor
      · intro w hw
        obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hw
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
        have small : a.1.length ≤ 1 := by
          simp [y,subP,atom,unitP,minusP] at ha
          rcases ha with rfl|rfl <;> decide
        have := ih.1 _ hb
        rw [List.length_append];omega
      obtain ⟨b,hb,sz⟩ := ih.2
      refine ⟨_,List.mem_flatMap.mpr ⟨([0],[(1,1)]),List.mem_cons_self,
        List.mem_map.mpr ⟨b,hb,rfl⟩⟩,?_⟩
      change ([0] ++ b.1).length = r+1
      simp [sz]
  have upper (p : Poly) (h : ∀ w ∈ p, w.1.length ≤ n+2) : degreeP p ≤ n+2 := by
    induction p with
    | nil => exact Nat.zero_le _
    | cons a l ih =>
      exact max_le (h a List.mem_cons_self) (ih (fun w hw => h w (List.mem_cons_of_mem _ hw)))
  change degreeP (power c y (n+2) ++ atom 3) = n+2
  apply le_antisymm
  · apply upper
    intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact (words _).1 _ h
    obtain rfl := List.mem_singleton.mp h
    change 1 ≤ n+2
    omega
  obtain ⟨w,hw,e⟩ := (words (n+2)).2
  exact e.ge.trans (degree_ge (List.mem_append_left (atom 3) hw))

theorem syntaxOK {c : FieldCode} {z : ℂ} (hc : Isolates c z) (r : ℕ) :
    R31Query57.Good 2 (power c (subP (atom 0) unitP) r) := by
  induction r with
  | zero => change R31Query57.Good 2 unitP; simp [R31Query57.Good,unitP]
  | succ r ih =>
    let p := subP (atom 0) unitP
    change R31Query57.Good 2 (mulP c p (power c p r))
    intro x hx
    refine ⟨?_,clear_mul hc _ _ x hx⟩
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    intro j hj
    rcases List.mem_append.mp hj with h|h
    · have hp : R31Query57.Good 2 p := by simp [R31Query57.Good,p,subP,minusP,unitP,atom]
      exact (hp a ha).1 _ h
    exact (ih b hb).1 _ h

theorem actualFamily {source : R31Query57.Request} (hc : Isolates (fieldQ source) (σ α)) (n : ℕ) :
    let u := familyQ source n
    R31Centres67.Actual α u ∧ splitList α u (repeatP K n) ∧
    readP α (graphP u) = linP K ^ (n+2) + X 3 ∧ Singular (readP α (graphP u)) := by
  intro u
  have good : R31Query57.Good 2 u.2.2.2.1.1 := syntaxOK hc _
  have sh : readP α u.2.2.2.1.1 = linP K ^ (n+2) := by
    change readP α (power (fieldQ source) (subP (atom 0) unitP) (n+2)) = _
    rw [read_pow hc,read_sub,read_atom,read_one];rfl
  have eq : readP α (graphP u) = readP α u.2.2.2.1.1 + X 3 := by
    rw [graphP,shiftP,read_append,read_atom];rfl
  have pos : 1 ≤ degreeP (graphP u) := by
    have h : ([3],[(1,1)]) ∈ graphP u := List.mem_append_right _ List.mem_cons_self
    exact degree_ge h
  refine ⟨⟨by change 3 ≤ 4;decide,pos,R31Resolve60.true_degree _ _,eq,
    R31Atlas59.transverse _ _ good,good⟩,⟨?_,?_⟩,eq.trans (by rw [sh]),by rw [eq,sh];exact singularPower _ _⟩
  · rw [sh,repeatP,List.prod_replicate]
  intro p hp
  obtain rfl := (List.mem_replicate.mp hp).2
  exact ⟨(totalDegree_sub _ _).trans (by simp),fun j hj => by
    rw [onlyZero hj];change 0 < 3;decide⟩
def ActualRun (α : K) (n : ℕ) (q : R31Query57.Request) : Prop :=
    R31Centres67.Actual α q ∧ splitList α q (repeatP K n) ∧
    Singular (readP α (graphP q)) ∧
    (∃ S, Schedule 3 (repeatP K n) S) ∧
    ∀ S, Schedule 3 (repeatP K n) S →
    ∃ (F : Type) (_ : Field F) (t : RingP K →+* F),
      RingHom.ker t = ideal α [torusEq q] ∧ SS t ≠ 0 ∧
      RingHom.ker (bareEval t) = Ideal.span {node K} ∧
      let H := before q n S
      ∃ i, (∃ ρ, Contract α q (tensorRows q H (block q (repeatP K n).prod))
        (i*2) t ρ (bareCoords t)) ∧
        ∀ k < 2, Chart α q n H i t k ∧ RingHom.ker (joinedEval t k) = strictEqs K k ∧
          FrameAt (⊥ : Ideal (Four K)) 4 (ram K) (polar K n k) ∧
          R31Image68.StrictChart (⊥ : Ideal (Four K)) 4 (ram K * (1 + polar K n k))

theorem runFor (eq : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4)
    (n : ℕ) (input : R31Centres67.Actual α q ∧ splitList α q (repeatP K n) ∧
      readP α (graphP q) = linP K ^ (n+2) + X 3 ∧ Singular (readP α (graphP q))) :
    ActualRun α n q := by
  obtain ⟨a,s,_,b⟩ := input
  refine ⟨a,s,b,R31Arrangement68.schedule _ _,?_⟩
  intro S hs
  obtain ⟨F,field,t,hk,su,ker,i,u,v⟩ := coordinateConsumer eq hd n S hs
  exact ⟨F,field,t,hk,su,ker,i,u,fun k h =>
    ⟨(v k h).1,(v k h).2.1,(v k h).2.2.1,(v k h).2.2.2.1⟩⟩

theorem actualRun {source : R31Query57.Request} (hc : Isolates (fieldQ source) (σ α)) (n : ℕ) :
    ActualRun α n (familyQ source n) :=
  runFor (q := familyQ source n) (σ := σ) hc rfl n (actualFamily hc n)

theorem observedApplication (g : Solver) (n : ℕ) :
    let r := observed (live_request g 1)
    letI := r.fld
    ActualRun r.α n (familyQ (movingQ 1) n) := by
  intro r
  let := r.fld
  let := r.nf
  exact actualRun (source := movingQ 1) (σ := r.σ) r.input.isolated n

theorem bothAtMinusOne (n : ℕ) :
    locusUnit (-1:ℚ) 1 (-1) 0 = 2 ∧
    opp n 0 (-1:ℚ) 1 (-1) = -1 ∧ opp n 1 (-1:ℚ) 1 (-1) = -1 ∧
    Test ℚ n 0 ∧ Test ℚ n 1 := by
  refine ⟨?_,?_,?_,transversal _ _ _,transversal _ _ _⟩ <;> norm_num [locusUnit,opp]

theorem branchNear (n : ℕ) :
    opp (n+1) 0 (0:ℚ) 1 (-1) ≠ -1 ∧ opp (n+1) 1 (0:ℚ) 1 (-1) ≠ -1 := by
  simp [opp]

theorem bothNonempty :
    ∃ (D : Cover) (e : Pair), highest D 0 e ∧
    ¬ Comparable D 0 ∧ Comparable (subdivide D e) 0 ∧
    ∃ U V, U ∈ subdivide D e ∧ V ∈ subdivide D e ∧ U ≠ V := by
  let x : Ray := (1,fun _ => 1)
  let y : Ray := (2,fun _ => -1)
  let U : Cell := {x,y}
  let D : Cover := {U}
  let e : Pair := (x,y)
  have hu : U ∈ D := Finset.mem_singleton_self _
  have hx : x ∈ U := by simp [U]
  have hy : y ∈ U := by simp [U]
  have ne : x ≠ y := fun s => by have := congrArg Prod.fst s;norm_num [x,y] at this
  have p : ordAt 0 x = 1 := rfl
  have m : ordAt 0 y = -1 := rfl
  have single : ∀ f ∈ corners D 0, f = e := by
    rintro ⟨u,v⟩ hf
    obtain ⟨T,ht,⟨a,b⟩,l,r⟩ := cornersIff.mp hf
    obtain rfl := Finset.mem_singleton.mp ht
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at a b
    have eq1 : u = x := a.resolve_right (by intro h;subst u;exact (by decide : ¬(0:ℤ) < -1) l)
    have eq2 : v = y := b.resolve_left (by intro h;subst v;exact (by decide : ¬(1:ℤ) < 0) r)
    exact Prod.ext eq1 eq2
  have co : e ∈ corners D 0 := cornersIff.mpr ⟨U,hu,⟨hx,hy⟩,by change 0 < (1:ℤ);decide,by change (-1:ℤ) < 0;decide⟩
  obtain ⟨a,b⟩ := children (e := e) hu hx hy
  refine ⟨D,e,⟨co,fun f h => by rw [single f h]⟩,?_,?_,_,_,a,b,?_⟩
  · rintro h
    rcases h U hu with t|t
    · have := t y hy;omega
    have := t x hx;omega
  · apply noConflict
    apply Finset.eq_empty_of_forall_notMem
    intro f hf
    have r := (starCover co).2.2 f hf
    rcases r with ⟨old,he⟩|⟨s,l,_⟩|⟨s,l,_⟩
    · exact he (single f old)
    · change ordAt 0 f.1 = ordAt 0 x + ordAt 0 y at s
      omega
    change ordAt 0 f.2 = ordAt 0 x + ordAt 0 y at s
    omega
  intro h
  have fr : x ≠ exceptional D e := fun eq => freshRay hu (eq ▸ hx)
  have v : x ∈ insert (exceptional D e) (U.erase y) :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,hx⟩)
  rw [← h] at v
  exact (Finset.mem_erase.mp ((Finset.mem_insert.mp v).resolve_left fr)).1 rfl

/-- Check that the existential invariant does not itself discharge the target. -/
theorem geometryIff (α : K) (q : R31Query57.Request) (H : Rows K q) (L : List (RingP K)) :
    Geometry α q H L ↔ ReadyFrames α q H L := by
  refine ⟨ready,?_⟩
  rintro ⟨B,p,h⟩
  let I := fun (_ : Cover) (T : List (Rows K q)) =>
    EndFrames α q (grow q H (strips q L ++ T)) L.prod
  refine ⟨I,⟨B,p,h⟩,?_,fun _ _ f _ => f⟩
  intro E T r i e _
  have id (W : Rows K q) : tensorRows q W [1] = W := by
    induction W with
    | nil => rfl
    | cons a W ih =>
      change (a*1)::tensorRows q W [1] = _
      rw [mul_one,ih]
  refine ⟨[1],⟨1,List.mem_cons_self,0,by simp [inc]⟩,?_⟩
  unfold I
  rw [← List.append_assoc,grow,List.foldl_append,List.foldl_cons,List.foldl_nil,id]
  exact r

theorem strongest (h : Bridge) :
    Supply ∧ Freeze69.SimultaneousGoal ∧ R31Arrangement68.Remaining ∧
    R31Arrangement68.Strong ∧ SplitFallback ∧ Freeze69.EndType ∧ Combined := by
  have s := supplyOfBridge h
  obtain ⟨w,r,p,f,t⟩ := Check69.strongest s
  exact ⟨s,w,r,p,f,t,(consume s).2.2.2⟩

theorem endpoint (h : Bridge)
    (r : R31Image68.OnRoots @R31Model69.AtModification)
    (c : R31Image68.OnChildren @R31Model69.AtModification)
    (p : R31Rows69.Need) (spec : solveSpec) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  R31Model69.Apply.combined r c (R31Rows69.assemble p).2 (remaining (supplyOfBridge h)) spec

theorem originalEnd (h : Bridge) : Freeze69.EndType :=
  Check69.finalApplication (supplyOfBridge h)
end R31Refine70
end

#check (R31Refine70.orderedRepair : R31Refine70.LocalGoal)
#check (R31Refine70.transversal : ∀ (K : Type) [Field K] (n k : ℕ), R31Refine70.Test K n k)
#check (R31Refine70.simultaneous : R31Refine70.Simultaneous)
#check (R31Refine70.supplyOfBridge : R31Refine70.Bridge → R31Tail69.Supply)
#check (R31Refine70.toRemaining : R31Refine70.Bridge → R31Arrangement68.Remaining)
#check (R31Refine70.legal : R31Refine70.Legal)
#check (R31Refine70.near : R31Refine70.Near)
#check (R31Refine70.consume : R31Tail69.Supply →
  R31Arrangement68.Remaining ∧ R31Centres67.SplitFallback ∧
  R31Tail69.Freeze69.EndType ∧ R31Refine70.Combined)
#check (R31Refine70.strongest : R31Refine70.Bridge →
  R31Tail69.Supply ∧ R31Tail69.Freeze69.SimultaneousGoal ∧ R31Arrangement68.Remaining ∧
  R31Arrangement68.Strong ∧ R31Centres67.SplitFallback ∧
  R31Tail69.Freeze69.EndType ∧ R31Refine70.Combined)
#check (R31Refine70.endpoint : R31Refine70.Bridge → R31Refine70.Combined)
#check (R31Refine70.originalEnd : R31Refine70.Bridge → R31Tail69.Freeze69.EndType)
#check (R31Tail69.remaining : R31Tail69.Supply → R31Arrangement68.Remaining)
#check (R31Model69.Apply.combined : R31Model69.Final)
#check (R31NewtonJoin68.newton : R31Faces66.NewtonStep)
#check (R31Nine66.nine_input : R31Join65.NineInput)
#check (R31Shift66.otherMoving : R31Join65.OtherMoving)
#check (R31Walk57.positive_iff : OAI.NumberTheory.EffectiveVojta.Solvers.solveSpec ↔
  ∃ g : R31Walk57.Solver, Partrec g ∧ R31Walk57.Positive g)

#check (R31Refine70.coordinateFrame : ∀ (K : Type) [Field K] (n k : ℕ),
  R31Tail69.FrameAt (⊥ : Ideal (R31Refine70.Four K)) 4 (R31Refine70.ram K)
    (R31Refine70.polar K n k))
#check (R31Refine70.branchFrame : ∀ (K : Type) [Field K] (n k : ℕ),
  R31Image68.StrictChart (⊥ : Ideal (R31Refine70.Four K)) 4
    (R31Refine70.ram K * (1 + R31Refine70.polar K n k)))
#check (R31Refine70.framesIff : ∀ {K F : Type} [Field K] [Field F] {α : K}
  {q : R31Query57.Request} {τ : R31Atlas59.RingP K →+* F},
  RingHom.ker τ = R31Atlas59.ideal α [R31Recipes58.torusEq q] →
  ∀ H p, R31Tail69.EndFrames α q H p ↔ R31Refine70.GenericFrames α q H p τ)
#check (R31Refine70.observedApplication : ∀ (g : R31Walk57.Solver) (n : ℕ),
  let r := R31Resolve60.observed (R31Recipes58.live_request g 1)
  letI := r.fld
  R31Refine70.ActualRun r.α n (R31Refine70.familyQ (R31Atlas59.movingQ 1) n))
set_option pp.universes true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.letVarTypes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 20000000
#check @R31Refine70.LocalGoal
#print R31Refine70.LocalGoal
#print axioms R31Refine70.LocalGoal
#check @R31Refine70.Chart
#print R31Refine70.Chart
#print axioms R31Refine70.Chart
#check @R31Refine70.Contract
#print R31Refine70.Contract
#print axioms R31Refine70.Contract
#check @R31Refine70.Test
#print R31Refine70.Test
#print axioms R31Refine70.Test
#check @R31Refine70.Simultaneous
#print R31Refine70.Simultaneous
#print axioms R31Refine70.Simultaneous
#check @R31Refine70.Step
#print R31Refine70.Step
#print axioms R31Refine70.Step
#check @R31Refine70.Comparable
#print R31Refine70.Comparable
#print axioms R31Refine70.Comparable
#check @R31Refine70.arrangement
#print R31Refine70.arrangement
#print axioms R31Refine70.arrangement
#check @R31Refine70.pencils
#print R31Refine70.pencils
#print axioms R31Refine70.pencils
#check @R31Refine70.ordersAt
#print R31Refine70.ordersAt
#print axioms R31Refine70.ordersAt
#check @R31Refine70.Geometry
#print R31Refine70.Geometry
#print axioms R31Refine70.Geometry
#check @R31Refine70.Bridge
#print R31Refine70.Bridge
#print axioms R31Refine70.Bridge
#check @R31Refine70.PowerList
#print R31Refine70.PowerList
#print axioms R31Refine70.PowerList
#check @R31Refine70.flats
#print R31Refine70.flats
#print axioms R31Refine70.flats
#check @R31Refine70.jobs
#print R31Refine70.jobs
#print axioms R31Refine70.jobs
#check @R31Refine70.highest
#print R31Refine70.highest
#print axioms R31Refine70.highest
#check @R31Refine70.exceptional
#print R31Refine70.exceptional
#print axioms R31Refine70.exceptional
#check @R31Refine70.subdivide
#print R31Refine70.subdivide
#print axioms R31Refine70.subdivide
#check @R31Refine70.opp
#print R31Refine70.opp
#print axioms R31Refine70.opp
#check @R31Refine70.polar
#print R31Refine70.polar
#print axioms R31Refine70.polar
#check @R31Refine70.locusUnit
#print R31Refine70.locusUnit
#print axioms R31Refine70.locusUnit
#check @R31Refine70.coords
#print R31Refine70.coords
#print axioms R31Refine70.coords
#check @R31Refine70.extra
#print R31Refine70.extra
#print axioms R31Refine70.extra
#check @R31Refine70.before
#print R31Refine70.before
#print axioms R31Refine70.before
#check @R31Refine70.Target
#print R31Refine70.Target
#print axioms R31Refine70.Target
#check @R31Refine70.Legal
#print R31Refine70.Legal
#print axioms R31Refine70.Legal
#check @R31Refine70.Near
#print R31Refine70.Near
#print axioms R31Refine70.Near
#check @R31Refine70.Combined
#print R31Refine70.Combined
#print axioms R31Refine70.Combined
#check @R31Refine70.consume
#print R31Refine70.consume
#print axioms R31Refine70.consume
#check @R31Refine70.specialize
#print R31Refine70.specialize
#print axioms R31Refine70.specialize
#check @R31Refine70.clearSmall
#print R31Refine70.clearSmall
#print axioms R31Refine70.clearSmall
#check @R31Refine70.contraction
#print R31Refine70.contraction
#print axioms R31Refine70.contraction
#check @R31Refine70.prodIn
#print R31Refine70.prodIn
#print axioms R31Refine70.prodIn
#check @R31Refine70.generated
#print R31Refine70.generated
#print axioms R31Refine70.generated
#check @R31Refine70.certify
#print R31Refine70.certify
#print axioms R31Refine70.certify
#check @R31Refine70.delta
#print R31Refine70.delta
#print axioms R31Refine70.delta
#check @R31Refine70.active
#print R31Refine70.active
#print axioms R31Refine70.active
#check @R31Refine70.packetPivot
#print R31Refine70.packetPivot
#print axioms R31Refine70.packetPivot
#check @R31Refine70.packets
#print R31Refine70.packets
#print axioms R31Refine70.packets
#check @R31Refine70.listEq
#print R31Refine70.listEq
#print axioms R31Refine70.listEq
#check @R31Refine70.bareIn
#print R31Refine70.bareIn
#print axioms R31Refine70.bareIn
#check @R31Refine70.independent
#print R31Refine70.independent
#print axioms R31Refine70.independent
#check @R31Refine70.eulerDiff
#print R31Refine70.eulerDiff
#print axioms R31Refine70.eulerDiff
#check @R31Refine70.transversal
#print R31Refine70.transversal
#print axioms R31Refine70.transversal
#check @R31Refine70.repairRows
#print R31Refine70.repairRows
#print axioms R31Refine70.repairRows
#check @R31Refine70.repairRatio
#print R31Refine70.repairRatio
#print axioms R31Refine70.repairRatio
#check @R31Refine70.chartLaw
#print R31Refine70.chartLaw
#print axioms R31Refine70.chartLaw
#check @R31Refine70.lastRows
#print R31Refine70.lastRows
#print axioms R31Refine70.lastRows
#check @R31Refine70.child
#print R31Refine70.child
#print axioms R31Refine70.child
#check @R31Refine70.orderedRepair
#print R31Refine70.orderedRepair
#print axioms R31Refine70.orderedRepair
#check @R31Refine70.freshRay
#print R31Refine70.freshRay
#print axioms R31Refine70.freshRay
#check @R31Refine70.children
#print R31Refine70.children
#print axioms R31Refine70.children
#check @R31Refine70.inherited
#print R31Refine70.inherited
#print axioms R31Refine70.inherited
#check @R31Refine70.keepSigns
#print R31Refine70.keepSigns
#print axioms R31Refine70.keepSigns
#check @R31Refine70.starCover
#print R31Refine70.starCover
#print axioms R31Refine70.starCover
#check @R31Refine70.rankLess
#print R31Refine70.rankLess
#print axioms R31Refine70.rankLess
#check @R31Refine70.newLower
#print R31Refine70.newLower
#print axioms R31Refine70.newLower
#check @R31Refine70.drop
#print R31Refine70.drop
#print axioms R31Refine70.drop
#check @R31Refine70.noConflict
#print R31Refine70.noConflict
#print axioms R31Refine70.noConflict
#check @R31Refine70.oneJob
#print R31Refine70.oneJob
#print axioms R31Refine70.oneJob
#check @R31Refine70.preserved
#print R31Refine70.preserved
#print axioms R31Refine70.preserved
#check @R31Refine70.simultaneous
#print R31Refine70.simultaneous
#print axioms R31Refine70.simultaneous
#check @R31Refine70.fixedSequence
#print R31Refine70.fixedSequence
#print axioms R31Refine70.fixedSequence
#check @R31Refine70.liftSteps
#print R31Refine70.liftSteps
#print axioms R31Refine70.liftSteps
#check @R31Refine70.ready
#print R31Refine70.ready
#print axioms R31Refine70.ready
#check @R31Refine70.supplyOfBridge
#print R31Refine70.supplyOfBridge
#print axioms R31Refine70.supplyOfBridge
#check @R31Refine70.toRemaining
#print R31Refine70.toRemaining
#print axioms R31Refine70.toRemaining
#check @R31Refine70.childMon
#print R31Refine70.childMon
#print axioms R31Refine70.childMon
#check @R31Refine70.orderChild
#print R31Refine70.orderChild
#print axioms R31Refine70.orderChild
#check @R31Refine70.principal
#print R31Refine70.principal
#print axioms R31Refine70.principal
#check @R31Refine70.principalAll
#print R31Refine70.principalAll
#print axioms R31Refine70.principalAll
#check @R31Refine70.bothOrders
#print R31Refine70.bothOrders
#print axioms R31Refine70.bothOrders
#check @R31Refine70.exactNode
#print R31Refine70.exactNode
#print axioms R31Refine70.exactNode
#check @R31Refine70.kernelAtNode
#print R31Refine70.kernelAtNode
#print axioms R31Refine70.kernelAtNode
#check @R31Refine70.strictPresentation
#print R31Refine70.strictPresentation
#print axioms R31Refine70.strictPresentation
#check @R31Refine70.saturatedChildren
#print R31Refine70.saturatedChildren
#print axioms R31Refine70.saturatedChildren
#check @R31Refine70.rational
#print R31Refine70.rational
#print axioms R31Refine70.rational
#check @R31Refine70.separate
#print R31Refine70.separate
#print axioms R31Refine70.separate
#check @R31Refine70.nzBase
#print R31Refine70.nzBase
#print axioms R31Refine70.nzBase
#check @R31Refine70.prodValid
#print R31Refine70.prodValid
#print axioms R31Refine70.prodValid
#check @R31Refine70.fraction
#print R31Refine70.fraction
#print axioms R31Refine70.fraction
#check @R31Refine70.presents
#print R31Refine70.presents
#print axioms R31Refine70.presents
#check @R31Refine70.pullOrd
#print R31Refine70.pullOrd
#print axioms R31Refine70.pullOrd
#check @R31Refine70.pullPoint
#print R31Refine70.pullPoint
#print axioms R31Refine70.pullPoint
#check @R31Refine70.bareEval
#print R31Refine70.bareEval
#print axioms R31Refine70.bareEval
#check @R31Refine70.joinedEval
#print R31Refine70.joinedEval
#print axioms R31Refine70.joinedEval
#check @R31Refine70.strictEqs
#print R31Refine70.strictEqs
#print axioms R31Refine70.strictEqs
#check @R31Refine70.strictMap
#print R31Refine70.strictMap
#print axioms R31Refine70.strictMap
#check @R31Refine70.finiteRatios
#print R31Refine70.finiteRatios
#print axioms R31Refine70.finiteRatios
#check @R31Refine70.properIff
#print R31Refine70.properIff
#print axioms R31Refine70.properIff
#check @R31Refine70.allContractions
#print R31Refine70.allContractions
#print axioms R31Refine70.allContractions
#check @R31Refine70.comparison
#print R31Refine70.comparison
#print axioms R31Refine70.comparison
#check @R31Refine70.Anchor
#print R31Refine70.Anchor
#print axioms R31Refine70.Anchor
#check @R31Refine70.changePivot
#print R31Refine70.changePivot
#print axioms R31Refine70.changePivot
#check @R31Refine70.inverseProduct
#print R31Refine70.inverseProduct
#print axioms R31Refine70.inverseProduct
#check @R31Refine70.Projects
#print R31Refine70.Projects
#print axioms R31Refine70.Projects
#check @R31Refine70.projectDelete
#print R31Refine70.projectDelete
#print axioms R31Refine70.projectDelete
#check @R31Refine70.projectKeep
#print R31Refine70.projectKeep
#print axioms R31Refine70.projectKeep
#check @R31Refine70.dropList
#print R31Refine70.dropList
#print axioms R31Refine70.dropList
#check @R31Refine70.keepList
#print R31Refine70.keepList
#print axioms R31Refine70.keepList
#check @R31Refine70.rangeAt
#print R31Refine70.rangeAt
#print axioms R31Refine70.rangeAt
#check @R31Refine70.chartProjection
#print R31Refine70.chartProjection
#print axioms R31Refine70.chartProjection
#check @R31Refine70.orderedProjection
#print R31Refine70.orderedProjection
#print axioms R31Refine70.orderedProjection
#check @R31Refine70.endProjection
#print R31Refine70.endProjection
#print axioms R31Refine70.endProjection
#check @R31Refine70.GenericFrames
#print R31Refine70.GenericFrames
#print axioms R31Refine70.GenericFrames
#check @R31Refine70.framesIff
#print R31Refine70.framesIff
#print axioms R31Refine70.framesIff
#check @R31Refine70.anchorPrincipal
#print R31Refine70.anchorPrincipal
#print axioms R31Refine70.anchorPrincipal
#check @R31Refine70.anchorAll
#print R31Refine70.anchorAll
#print axioms R31Refine70.anchorAll
#check @R31Refine70.ram
#print R31Refine70.ram
#print axioms R31Refine70.ram
#check @R31Refine70.denOpen
#print R31Refine70.denOpen
#print axioms R31Refine70.denOpen
#check @R31Refine70.passingList
#print R31Refine70.passingList
#print axioms R31Refine70.passingList
#check @R31Refine70.localAxes
#print R31Refine70.localAxes
#print axioms R31Refine70.localAxes
#check @R31Refine70.descend
#print R31Refine70.descend
#print axioms R31Refine70.descend
#check @R31Refine70.axisPrime
#print R31Refine70.axisPrime
#print axioms R31Refine70.axisPrime
#check @R31Refine70.separateAxes
#print R31Refine70.separateAxes
#print axioms R31Refine70.separateAxes
#check @R31Refine70.divideAxes
#print R31Refine70.divideAxes
#print axioms R31Refine70.divideAxes
#check @R31Refine70.primeAxes
#print R31Refine70.primeAxes
#print axioms R31Refine70.primeAxes
#check @R31Refine70.reducedAxes
#print R31Refine70.reducedAxes
#print axioms R31Refine70.reducedAxes
#check @R31Refine70.offAxes
#print R31Refine70.offAxes
#print axioms R31Refine70.offAxes
#check @R31Refine70.axesRank
#print R31Refine70.axesRank
#print axioms R31Refine70.axesRank
#check @R31Refine70.independentJet
#print R31Refine70.independentJet
#print axioms R31Refine70.independentJet
#check @R31Refine70.coordinateFrame
#print R31Refine70.coordinateFrame
#print axioms R31Refine70.coordinateFrame
#check @R31Refine70.branchFrame
#print R31Refine70.branchFrame
#print axioms R31Refine70.branchFrame
#check @R31Refine70.coordinateConsumer
#print R31Refine70.coordinateConsumer
#print axioms R31Refine70.coordinateConsumer
#check @R31Refine70.markedFlat
#print R31Refine70.markedFlat
#print axioms R31Refine70.markedFlat
#check @R31Refine70.chainChoice
#print R31Refine70.chainChoice
#print axioms R31Refine70.chainChoice
#check @R31Refine70.traceMon
#print R31Refine70.traceMon
#print axioms R31Refine70.traceMon
#check @R31Refine70.packetPrincipal
#print R31Refine70.packetPrincipal
#print axioms R31Refine70.packetPrincipal
#check @R31Refine70.carryPrincipal
#print R31Refine70.carryPrincipal
#print axioms R31Refine70.carryPrincipal
#check @R31Refine70.carryPower
#print R31Refine70.carryPower
#print axioms R31Refine70.carryPower
#check @R31Refine70.legal
#print R31Refine70.legal
#print axioms R31Refine70.legal
#check @R31Refine70.near
#print R31Refine70.near
#print axioms R31Refine70.near
#check @R31Refine70.singularPower
#print R31Refine70.singularPower
#print axioms R31Refine70.singularPower
#check @R31Refine70.actualFamily
#print R31Refine70.actualFamily
#print axioms R31Refine70.actualFamily
#check @R31Refine70.ActualRun
#print R31Refine70.ActualRun
#print axioms R31Refine70.ActualRun
#check @R31Refine70.runFor
#print R31Refine70.runFor
#print axioms R31Refine70.runFor
#check @R31Refine70.actualRun
#print R31Refine70.actualRun
#print axioms R31Refine70.actualRun
#check @R31Refine70.observedApplication
#print R31Refine70.observedApplication
#print axioms R31Refine70.observedApplication
#check @R31Refine70.bothAtMinusOne
#print R31Refine70.bothAtMinusOne
#print axioms R31Refine70.bothAtMinusOne
#check @R31Refine70.branchNear
#print R31Refine70.branchNear
#print axioms R31Refine70.branchNear
#check @R31Refine70.bothNonempty
#print R31Refine70.bothNonempty
#print axioms R31Refine70.bothNonempty
#check @R31Refine70.strongest
#print R31Refine70.strongest
#print axioms R31Refine70.strongest
#check @R31Refine70.endpoint
#print R31Refine70.endpoint
#print axioms R31Refine70.endpoint
#check @R31Refine70.originalEnd
#print R31Refine70.originalEnd
#print axioms R31Refine70.originalEnd
#check @R31Refine70.familyQ
#print R31Refine70.familyQ
#print axioms R31Refine70.familyQ
#check @R31Refine70.syntaxOK
#print R31Refine70.syntaxOK
#print axioms R31Refine70.syntaxOK
#check @R31Refine70.geometryIff
#print R31Refine70.geometryIff
#print axioms R31Refine70.geometryIff
#check @R31Refine70.syntaxDegree
#print R31Refine70.syntaxDegree
#print axioms R31Refine70.syntaxDegree
#check @R31Tail69.Supply
#print R31Tail69.Supply
#print axioms R31Tail69.Supply
#check @R31Tail69.ReadyFrames
#print R31Tail69.ReadyFrames
#print axioms R31Tail69.ReadyFrames
#check @R31Tail69.EndFrames
#print R31Tail69.EndFrames
#print axioms R31Tail69.EndFrames
#check @R31Tail69.FrameAt
#print R31Tail69.FrameAt
#print axioms R31Tail69.FrameAt
#check @R31Tail69.remaining
#print R31Tail69.remaining
#print axioms R31Tail69.remaining
#check @R31Tail69.fromFrames
#print R31Tail69.fromFrames
#print axioms R31Tail69.fromFrames
#check @R31Tail69.uniformRows
#print R31Tail69.uniformRows
#print axioms R31Tail69.uniformRows
#check @R31Tail69.appendAxis
#print R31Tail69.appendAxis
#print axioms R31Tail69.appendAxis
#check @R31Tail69.Check69.finalApplication
#print R31Tail69.Check69.finalApplication
#print axioms R31Tail69.Check69.finalApplication
#check @R31Tail69.Check69.strongest
#print R31Tail69.Check69.strongest
#print axioms R31Tail69.Check69.strongest
#check @R31Arrangement68.ofTail
#print R31Arrangement68.ofTail
#print axioms R31Arrangement68.ofTail
#check @R31Arrangement68.prefixLaw
#print R31Arrangement68.prefixLaw
#print axioms R31Arrangement68.prefixLaw
#check @R31NewtonJoin68.newton
#print R31NewtonJoin68.newton
#print axioms R31NewtonJoin68.newton
#check @R31Nine66.nine_input
#print R31Nine66.nine_input
#print axioms R31Nine66.nine_input
#check @R31Shift66.otherMoving
#print R31Shift66.otherMoving
#print axioms R31Shift66.otherMoving
#check @R31Walk57.positive_iff
#print R31Walk57.positive_iff
#print axioms R31Walk57.positive_iff
#check @R31Model69.Apply.combined
#print R31Model69.Apply.combined
#print axioms R31Model69.Apply.combined
#check @R31Rows69.assemble
#print R31Rows69.assemble
#print axioms R31Rows69.assemble
#check @R31Model69.transport
#print R31Model69.transport
#print axioms R31Model69.transport
#check @R31Image68.application
#print R31Image68.application
#print axioms R31Image68.application
#check @R31Plane68.planeIff
#print R31Plane68.planeIff
#print axioms R31Plane68.planeIff
#check @R31Recipes58.primeGuard
#print R31Recipes58.primeGuard
#print axioms R31Recipes58.primeGuard
#check @R31Recipes58.extract
#print R31Recipes58.extract
#print axioms R31Recipes58.extract
#check @R31ShiftFreeze66.Full
#print R31ShiftFreeze66.Full
#print axioms R31ShiftFreeze66.Full
#print R31Tail69.Freeze69.EndType
#print R31Arrangement68.Remaining
#print R31Arrangement68.Strong
#print R31Centres67.SplitFallback
#print R31Centres67.PowerRow
#print R31Centres67.ImageIdeal
#print R31Centres67.Ratio
#print R31Image68.SupportAt
#print R31Image68.PrimeSupport
#print R31Rows69.Need
#print R31Rows69.Missing
#print R31Image68.OnRoots
#print R31Image68.OnChildren
#print R31Image68.High
#print R31Model69.AtModification
#print R31Model69.Modification
#print R31Repair67.AtRoots
#print R31Repair67.AtChildren
#print R31Plane68.Outside
#print R31Centres67.HighRoots
#print R31Centres67.HighChildren
#print R31ShiftFreeze66.Full
#print R31Assembly64.ServiceResult
#print R31Recipes58.primeGuard
#print R31Recipes58.extract
#print OAI.NumberTheory.EffectiveVojta.Solvers.solveSpec
#print R31Join65.Result
#print R31Join65.NineInput
#print R31Join65.OtherMoving
#print R31Faces66.NewtonStep
#print R31Tail69.plan
#print R31Tail69.strips
#print R31Tail69.block
#print R31Refine70.bareCoords
#print R31Refine70.coords
#print R31Refine70.strictEqs
#print R31Refine70.extra
#print R31Refine70.before
#print R31Refine70.familyQ

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names : List Name := [`R31Refine70.LocalGoal,`R31Refine70.Chart,`R31Refine70.Contract,`R31Refine70.Test,`R31Refine70.Simultaneous,`R31Refine70.Step,`R31Refine70.Comparable,`R31Refine70.arrangement,`R31Refine70.pencils,`R31Refine70.ordersAt,`R31Refine70.Geometry,`R31Refine70.Bridge,`R31Refine70.PowerList,`R31Refine70.flats,`R31Refine70.jobs,`R31Refine70.highest,`R31Refine70.exceptional,`R31Refine70.subdivide,`R31Refine70.opp,`R31Refine70.polar,`R31Refine70.locusUnit,`R31Refine70.coords,`R31Refine70.extra,`R31Refine70.before,`R31Refine70.Target,`R31Refine70.Legal,`R31Refine70.Near,`R31Refine70.Combined,`R31Refine70.consume,`R31Refine70.specialize,`R31Refine70.clearSmall,`R31Refine70.contraction,`R31Refine70.prodIn,`R31Refine70.generated,`R31Refine70.certify,`R31Refine70.delta,`R31Refine70.active,`R31Refine70.packetPivot,`R31Refine70.packets,`R31Refine70.listEq,`R31Refine70.bareIn,`R31Refine70.independent,`R31Refine70.eulerDiff,`R31Refine70.transversal,`R31Refine70.repairRows,`R31Refine70.repairRatio,`R31Refine70.chartLaw,`R31Refine70.lastRows,`R31Refine70.child,`R31Refine70.orderedRepair,`R31Refine70.freshRay,`R31Refine70.children,`R31Refine70.inherited,`R31Refine70.keepSigns,`R31Refine70.starCover,`R31Refine70.rankLess,`R31Refine70.newLower,`R31Refine70.drop,`R31Refine70.noConflict,`R31Refine70.oneJob,`R31Refine70.preserved,`R31Refine70.simultaneous,`R31Refine70.fixedSequence,`R31Refine70.liftSteps,`R31Refine70.ready,`R31Refine70.supplyOfBridge,`R31Refine70.toRemaining,`R31Refine70.childMon,`R31Refine70.orderChild,`R31Refine70.principal,`R31Refine70.principalAll,`R31Refine70.bothOrders,`R31Refine70.exactNode,`R31Refine70.kernelAtNode,`R31Refine70.strictPresentation,`R31Refine70.saturatedChildren,`R31Refine70.rational,`R31Refine70.separate,`R31Refine70.nzBase,`R31Refine70.prodValid,`R31Refine70.fraction,`R31Refine70.presents,`R31Refine70.pullOrd,`R31Refine70.pullPoint,`R31Refine70.bareEval,`R31Refine70.joinedEval,`R31Refine70.strictEqs,`R31Refine70.strictMap,`R31Refine70.finiteRatios,`R31Refine70.properIff,`R31Refine70.allContractions,`R31Refine70.comparison,`R31Refine70.Anchor,`R31Refine70.changePivot,`R31Refine70.inverseProduct,`R31Refine70.Projects,`R31Refine70.projectDelete,`R31Refine70.projectKeep,`R31Refine70.dropList,`R31Refine70.keepList,`R31Refine70.rangeAt,`R31Refine70.chartProjection,`R31Refine70.orderedProjection,`R31Refine70.endProjection,`R31Refine70.GenericFrames,`R31Refine70.framesIff,`R31Refine70.anchorPrincipal,`R31Refine70.anchorAll,`R31Refine70.ram,`R31Refine70.denOpen,`R31Refine70.passingList,`R31Refine70.localAxes,`R31Refine70.descend,`R31Refine70.axisPrime,`R31Refine70.separateAxes,`R31Refine70.divideAxes,`R31Refine70.primeAxes,`R31Refine70.reducedAxes,`R31Refine70.offAxes,`R31Refine70.axesRank,`R31Refine70.independentJet,`R31Refine70.coordinateFrame,`R31Refine70.branchFrame,`R31Refine70.coordinateConsumer,`R31Refine70.markedFlat,`R31Refine70.chainChoice,`R31Refine70.traceMon,`R31Refine70.packetPrincipal,`R31Refine70.carryPrincipal,`R31Refine70.carryPower,`R31Refine70.legal,`R31Refine70.near,`R31Refine70.singularPower,`R31Refine70.actualFamily,`R31Refine70.ActualRun,`R31Refine70.runFor,`R31Refine70.actualRun,`R31Refine70.observedApplication,`R31Refine70.bothAtMinusOne,`R31Refine70.branchNear,`R31Refine70.bothNonempty,`R31Refine70.strongest,`R31Refine70.endpoint,`R31Refine70.originalEnd,`R31Refine70.familyQ,`R31Refine70.syntaxOK,`R31Refine70.geometryIff,`R31Refine70.syntaxDegree,`R31Tail69.Supply,`R31Tail69.ReadyFrames,`R31Tail69.EndFrames,`R31Tail69.FrameAt,`R31Tail69.remaining,`R31Tail69.fromFrames,`R31Tail69.uniformRows,`R31Tail69.appendAxis,`R31Tail69.Check69.finalApplication,`R31Tail69.Check69.strongest,`R31Arrangement68.ofTail,`R31Arrangement68.prefixLaw,`R31NewtonJoin68.newton,`R31Nine66.nine_input,`R31Shift66.otherMoving,`R31Walk57.positive_iff,`R31Model69.Apply.combined,`R31Rows69.assemble,`R31Model69.transport,`R31Image68.application,`R31Plane68.planeIff,`R31Recipes58.primeGuard,`R31Recipes58.extract,`R31ShiftFreeze66.Full]
  for n in names do
    let some ci := env.find? n | throwError "UNRESOLVED_TYPE {n}"
    IO.println s!"TYPE_STAMP {n} {hash ci.type}"
