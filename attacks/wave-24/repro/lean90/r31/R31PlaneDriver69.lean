import R31Rows69
import R31PlaneFreeze69
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31PlaneDriver69
open R31Rows69
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31General64 (spanOne)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData Criterion Singular)
open R31Centres67
open R31Repair67 (Sq)
open R31Plane68
open R31Faces66 (Star Edge gap)
open R31Image68 (rel Laurent sectionAt Restricts ReducedChart trim)
variable {K F R : Type} [Field K] [Field F] [CommRing R] {α : K} {σ : K →+* ℂ}
  {q : Request} {a : State} {f : Solver} {H G : Rows K q}

/- A live order-six recurrence. Its selected pair has a double root
   on an exposed edge, so all guards of Outside hold at once. -/
open R31Faces66 (Power wt Dep bX bY bT bXY)
def polySeq (L n : ℕ) := ((n:ℤ) - L)^2 * Example.seq n
def coefficients : Fin 6 → ℤ := ![-8,12,-18,13,-9,3]
def block := skolemPeriod 6
def witness := dataOf coefficients (polySeq block) 0
def double (L : ℕ) := Polynomial.C ((L:ℂ)^2) * (Polynomial.X - 1)^2
def graph (a : K) : RingP K := C a * (X 0 - 1)^2 * (1+X 1) + X 2
def xx : Power := bX + bX
def xxy : Power := xx + bY
def triple : Finset Power := {0,bX,xx}

theorem blockPos : 0 < block := Nat.factorial_pos _

theorem rec6 (L : ℕ) : ∃ H, IsRecurrence 6 H coefficients (polySeq L) := by
  let B := (Finset.univ.sup fun i => (coefficients i).natAbs) +
    ((Finset.range 6).sup fun j => (polySeq L j).natAbs)
  refine ⟨B,?_,?_,fun i => ?_,fun n hn => ?_⟩
  · intro n
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_four]
    change polySeq L (n+6) = -8 * polySeq L n + (12 * polySeq L (n+1) +
      (-18 * polySeq L (n+2) + 13 * polySeq L (n+3) + -9 * polySeq L (n+4) + 3 * polySeq L (n+5)))
    unfold polySeq
    rw [Example.step (n+4),Example.step (n+3),Example.step (n+2),Example.step (n+1),Example.step n]
    push_cast
    ring
  · norm_num [recurrenceCharPoly,Fin.sum_univ_succ,coefficients,Polynomial.coeff_zero_eq_eval_zero]
  · have h : (coefficients i).natAbs ≤ B :=
      (Finset.le_sup (f := fun j => (coefficients j).natAbs) (Finset.mem_univ i)).trans
        (Nat.le_add_right _ _)
    exact (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr h)
  have h : (polySeq L n).natAbs ≤ B :=
    (Finset.le_sup (f := fun j => (polySeq L j).natAbs) (Finset.mem_range.mpr hn)).trans
      (Nat.le_add_left _ _)
  exact (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr h)

theorem form6 (L : ℕ) (hl : 0 < L) :
    IsClassForm (polySeq L) L 0 (Example.bases L) (fun _ => double L) := by
  obtain ⟨a,b,_⟩ := Moving.form L 0 hl
  refine ⟨a,b,?_,?_⟩
  · intro i hi
    have he := congrArg (Polynomial.eval (0:ℂ)) hi
    have hn : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
    simp [double,hn] at he
  intro m
  rw [Nat.add_zero,polySeq,Int.cast_mul,Example.trace,expPolySum,Fin.sum_univ_two,pow_mul,pow_mul]
  simp [double,Example.bases]
  ring

theorem present6 : Presented witness (Example.bases block) (fun _ => double block) := by
  obtain ⟨H,h⟩ := rec6 block
  exact ⟨6,H,coefficients,polySeq block,0,h,blockPos,rfl,form6 block blockPos,by decide⟩

theorem reading [NumberField K] (k : ℕ) (hi : InputData σ α (ask (seedState witness k))) :
    let u := ask (seedState witness k)
    dimQ u = 3 ∧ readP α (graphP u) = graph ((block:K)^2) := by
  have he : MvPolynomial.map σ (C ((block:K)^2)*(X 0-1)^2) =
      Polynomial.eval₂RingHom C (X 0) (double block) := by
    rw [double,map_mul,map_mul,map_C,map_pow σ,map_natCast σ,
      map_pow (MvPolynomial.map σ),map_pow (Polynomial.eval₂RingHom C (X 0)),
      map_sub,map_sub,map_one,map_one,map_X]
    change _ = Polynomial.eval₂ C (X 0) (Polynomial.C ((block:ℂ)^2)) *
      (Polynomial.eval₂ C (X 0) Polynomial.X - 1)^2
    rw [Polynomial.eval₂_C,Polynomial.eval₂_X]
  have h := R31Faces66.descend present6 k hi _ he
  exact ⟨h.1,h.2.1⟩

theorem graphCoeff (a : K) (e : Power) :
    (graph a).coeff e = a * (((if xx = e then 1 else 0) - (if bX = e then 1 else 0)
      - (if bX = e then 1 else 0) + (if 0 = e then 1 else 0)) +
      ((if xxy = e then 1 else 0) - (if bXY = e then 1 else 0)
      - (if bXY = e then 1 else 0) + (if bY = e then 1 else 0))) +
      (if bT = e then 1 else 0) := by
  have form : graph a = C a * ((X 0 * X 0 - X 0 - X 0 + 1) +
      (X 0*X 0*X 1-X 0*X 1-X 0*X 1+X 1)) + X 2 := by unfold graph; ring
  rw [form,show (1:RingP K) = monomial 0 1 by rw [← C_apply,map_one]]
  simp only [R31Faces66.cadd,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_sub,
    X,monomial_mul_monomial,MvPolynomial.coeff_monomial,one_mul,bT,xxy,xx,bXY,bX,bY]
  rfl

theorem guards [CharZero K] (a : K) (ha : a ≠ 0) : Singular (graph a) ∧ ¬ InBox (graph a) := by
  let w : ℕ → ℤ := fun i => if i = 0 then 0 else 1
  have sx : wt w bX = 0 := by simp [wt,bX,w]
  have sy : wt w bY = 1 := by simp [wt,bY,w]
  have st : wt w bT = 1 := by simp [wt,bT,w]
  have join (e f : Power) : wt w (e+f) = wt w e + wt w f := by
    unfold wt
    rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]
  have sxx : wt w xx = 0 := by rw [xx,join,sx,zero_add]
  have sxy : wt w bXY = 1 := by rw [bXY,join,sx,sy,zero_add]
  have sxxy : wt w xxy = 1 := by rw [xxy,join,sxx,sy,zero_add]
  have sz : wt w 0 = 0 := by simp [wt]
  have hx : bX ≠ 0 := fun h => by simpa [bX] using congrArg (fun t : Power => t 0) h
  have hxx : xx ≠ 0 := fun h => by
    simpa [xx,bX] using congrArg (fun t : Power => t 0) h
  have hsep : bX ≠ xx := fun h => by
    simpa [xx,bX] using congrArg (fun t : Power => t 0) h
  have sw (e : Power) (he : e ∈ triple) : wt w e = 0 := by
    simp only [triple,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact sz
    · exact sx
    exact sxx
  have sep (e f : Power) (a : wt w e = 1) (b : wt w f = 0) : e ≠ f := by
    rintro rfl
    omega
  have cf (e) (he : e ∈ triple) :
      (graph a).coeff e = a * ((if xx = e then 1 else 0) - (if bX = e then 1 else 0)
        - (if bX = e then 1 else 0) + (if 0 = e then 1 else 0)) := by
    rw [graphCoeff]
    have h := sw _ he
    simp [sep _ _ sxxy h,sep _ _ sxy h,sep _ _ sy h,sep _ _ st h]
  have c0 : (graph a).coeff 0 = a := by rw [cf _ (by simp [triple])];simp [hx,hxx]
  have c1 : (graph a).coeff bX = -2*a := by
    rw [cf _ (by simp [triple])]; simp [hsep.symm,hx.symm]; ring
  have c2 : (graph a).coeff xx = a := by
    rw [cf _ (by simp [triple])]; simp [hsep,hxx.symm]
  constructor
  · refine ⟨w,0,triple,⟨0,by simp [triple]⟩,?_,?_,sw,K,inferInstance,RingHom.id K,
      fun _ => 1,fun _ => one_ne_zero,?_⟩
    · intro e he
      apply mem_support_iff.mpr
      simp only [triple,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact c0.trans_ne ha
      · rw [c1]; exact mul_ne_zero (by norm_num) ha
      exact c2.trans_ne ha
    · intro e he
      by_cases h : e ∈ triple
      · exact ⟨(sw _ h).ge,fun _ => h⟩
      have rest : e = xxy ∨ e = bXY ∨ e = bY ∨ e = bT := by
        by_contra! hf
        simp only [triple,Finset.mem_insert,Finset.mem_singleton,not_or] at h
        apply mem_support_iff.mp he
        rw [graphCoeff]
        simp [Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2,hf.1.symm,hf.2.1.symm,hf.2.2.1.symm,hf.2.2.2.symm]
      have eq : wt w e = 1 := by
        rcases rest with rfl|rfl|rfl|rfl
        · exact sxxy
        · exact sxy
        · exact sy
        exact st
      rw [eq];norm_num
    let u := fun e : Power => (RingHom.id K) ((graph a).coeff e) * e.prod (fun _ n => (1:K)^n)
    have sum (v : Power → K) : ∑ e ∈ triple, v e = v 0 + (v bX + v xx) := by
      simp [triple,hx.symm,hxx.symm,hsep]
    have val (e : Power) : u e = (graph a).coeff e := by simp [u]
    change Dep triple u
    constructor
    · rw [sum,val,val,val,c0,c1,c2];ring
    intro i
    rw [sum,val,val,val,c0,c1,c2,xx,Finsupp.add_apply,Finsupp.zero_apply,Nat.cast_zero,Nat.cast_add]
    ring
  rintro ⟨A,B,U,D,hb⟩
  apply ha
  rw [← c2,hb,boxCoeff]
  simp [hxx.symm,hsep,sep _ _ sy sxx,sep _ _ sxy sxx,sep _ _ st sxx]

theorem legal : R31Plane69Private.Legal := by
  have hk := period_pos witness
  have req := R31Faces66.requiredPair present6 silent 0 hk
  let o := observed req
  let := o.fld
  let := o.nf
  obtain ⟨hd,hg⟩ := reading 0 o.input
  have ha : (block:o.K)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr blockPos.ne')
  have g := guards _ ha
  rw [← hg] at g
  refine ⟨witness,pair_live present6 (Example.shape _) rfl,hk,?_,silence req,req,g.1,hd,?_,g.2⟩
  · apply R31Faces66.different o.input
    intro M _
    rw [hg]
    simp only [graph,map_add,map_mul,map_pow,map_sub,eval_C,eval_X,map_one,zero_sub,
      neg_sq,one_pow,mul_one,add_zero]
    intro e
    have he : ((block^2+Moving.P*M : ℕ) : o.K) = 0 := by
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,e]; ring
    have ne : 0 < block^2+Moving.P*M := Nat.add_pos_left (pow_pos blockPos _) _
    exact (Nat.cast_ne_zero.mpr ne.ne') he
  rintro ⟨_,p,_,hp⟩
  apply g.2
  refine ⟨_,_,_,_,hp.trans (Eq.trans ?_ (nodeBox p 1 1))⟩
  simp [R31Repair67.square,node]

theorem arcs : R31Plane69Private.Arcs := by
  intro c n h d l norm proj
  constructor
  · intro j
    cases c <;> simp [sections,coeffU,d,norm,l,pow_add] <;> ring_nf <;> trivial
  intro he
  subst h
  cases c <;> norm_num [norm,d,l,proj]

/-- Actual polynomial controls for both tests, built on the same field code.
    No reachability claim for these requests. -/
def raw (c : Bool) : Poly :=
  if c then [([1,1],[(1,1)]),([1],[(-2,1)]),([0,0,0,0,0,0],[(-1,1)]),
    ([0,0,0,0],[(-3,1)]),([0,0],[(-3,1)])]
  else [([1,1],[(1,1)]),([1],[(-2,1)]),([],[(2,1)]),([0,0,0],[(-1,1)]),
    ([0,0],[(3,1)]),([0],[(-3,1)])]
def test (u : Request) (c : Bool) : Request := (u.1,u.2.1,3,(raw c,atom 1),0)

theorem literal (α : K) (c : Bool) :
    readP α (raw c) = (X 1-1)^2 - (centreU c (X 0))^3 := by
  cases c <;> norm_num [R31Atlas59.readP,raw,word_eval,Coeff.eval,centreU] <;> simp only [map_ofNat] <;> ring

theorem actualStress [NumberField K] (hi : InputData σ α q) (c : Bool) :
    let u := test q c
    Actual α u ∧ dimQ u = 3 ∧ readP α (graphP u) = cuspPoly K c ∧
      Prepared α u c ∧ (pointRows K u c).length = 4 := by
  intro u
  have hd : dimQ u = 3 := rfl
  have good : R31Query57.Good 1 (raw c) := by cases c <;> simp [R31Query57.Good,raw]
  have eq : readP α (graphP u) = cuspPoly K c := by
    change readP α (raw c ++ atom 2) = _
    rw [read_append,read_atom,literal,cuspPoly,add_comm]
  have act : Actual α u :=
    ⟨hd.ge,degree_ge (t := ([dimQ u-1],[(1,1)])) (List.mem_append.mpr (Or.inr List.mem_cons_self)),true_degree _ _,
      by rw [graphP,shiftP,read_append,read_atom],R31Atlas59.transverse _ _ good,good⟩
  have hc : Isolates (fieldQ u) (σ α) := hi.isolated
  obtain ⟨m,p,n,e,_⟩ := firstStep hc hd c
  obtain ⟨fac,tr⟩ := localLaw c (degreeP (graphP u))
  exact ⟨act,hd,eq,⟨degreeBound c eq,frame K hd c,fac,tr,m,p,n,e⟩,rfl⟩

theorem examples : ∃ (L : Type) (_ : Field L) (β : L) (u : Bool → Request),
    ∀ c, Actual β (u c) ∧ dimQ (u c) = 3 ∧ readP β (graphP (u c)) = cuspPoly L c ∧
      Prepared β (u c) c ∧ (pointRows L (u c) c).length = 4 := by
  let o := observed (R31Faces66.requiredPair present6 silent 0 (period_pos witness))
  let := o.fld
  let := o.nf
  exact ⟨o.K,o.fld,o.α,_,actualStress o.input⟩

/-- The two possible leading coordinates have no common regular pivot
    at the origin. A candidate denominator must vanish there. -/
theorem noRatio (a b : RingP ℚ)
    (bad : a * X 0^2 = b * X 1 ∨ a * X 1 = b * X 0^2) :
    MvPolynomial.eval (fun _ => (0:ℚ)) b = 0 := by
  let kill := fun j : ℕ => MvPolynomial.eval₂Hom (C : ℚ →+* RingP ℚ)
    (fun i : ℕ => if i = j then 0 else X i)
  let zero := MvPolynomial.eval (fun _ : ℕ => (0:ℚ))
  have retract (j : ℕ) : zero.comp (kill j) = zero := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [zero,kill]
    intro i
    by_cases hi : i = j <;> simp [zero,kill,hi]
  rcases bad with h|h
  · have e := congrArg (kill 0) h
    have hz : kill 0 b = 0 := by
      apply (mul_eq_zero.mp (show kill 0 b * X 1 = 0 by simpa [kill] using e.symm)).resolve_right
      exact X_ne_zero _
    change zero b = 0
    rw [← retract 0,RingHom.comp_apply,hz,map_zero]
  have e := congrArg (kill 1) h
  have hz : kill 1 b = 0 := by
    apply (mul_eq_zero.mp (show kill 1 b * X 0^2 = 0 by simpa [kill] using e.symm)).resolve_right
    exact pow_ne_zero _ (X_ne_zero _)
  change zero b = 0
  rw [← retract 1,RingHom.comp_apply,hz,map_zero]

theorem controls : R31Plane69Private.Control := ⟨legal,R31Plane68.legalCase,arcs⟩
theorem localCheck : R31Plane69Private.LocalLaw := localLaw
theorem coverage : R31Plane69Private.Cover := fun c h x y s t => cover c h x y s t
theorem finiteCheck : R31Plane69Private.PointCharts := fun c d x y t e => pointBlow c d x y t e
theorem splitCheck : R31Plane69Private.SplitCentre := fun i x y t => splitCentre i x y t
theorem emptyCheck : R31Plane69Private.NoChart := fun hi W τ ht v hv hj hz I im =>
  noChart hi W τ ht v hv hj hz I im
theorem stressCheck : R31Plane69Private.Stress := fun hi hd c hg => stress hi hd c hg
theorem scheduleCheck : R31Plane69Private.Schedule := fun hi hd h => schedule hi hd h
theorem interfaceCheck : R31Plane69Private.Interface := R31Rows69.assemble
theorem application : R31Plane69Private.Application := applyOutside
theorem finalUse : R31Plane69Private.Final := applyRows
theorem originalUse (out : R31Plane69Private.Objective) (sp : SplitFallback) (ro : HighRoots)
    (ch : HighChildren) (hs : solveSpec) : R31ShiftFreeze66.Full :=
  (application out sp ro ch hs).1

end R31PlaneDriver69
end
