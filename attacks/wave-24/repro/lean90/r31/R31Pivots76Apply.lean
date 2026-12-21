import R31Pivots76

/-! A second family, the live orbit, and the exact residual guard. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Pivots76.Apply
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Plane68 R31Rows69 R31Seven70
open R31Repair67 (Sq)
open R31Image68 (rel Laurent OnRoots)
open R31Supply72.Apply (Pivots graphOfPivots build)
open R31Newton67 (Lat axis chi chi_smul chi_axis down)
open R31Roots72 (axisNN dx monAxisPower)
open scoped Classical
variable {K : Type} [Field K] {α : K} {q : Request} {σ : K →+* ℂ} {r : ℕ}

/-- An arbitrary horizontal row of powers of X=x-b, an independent
monomial X^m y^n, and the graph coordinate. -/
def horizontal (m n : ℕ) (e : Fin r → ℕ) : Fin (r+2) → Lat 3 :=
  Fin.cases (axis 2) (Fin.cases ((m:ℤ) • axis 0 + (n:ℤ) • axis 1)
    (fun i => (e i:ℤ) • axis 0))

theorem noHorizontalCollision (m n : ℕ) (e : Fin r → ℕ) (c : Fin (r+2) → K) (b : K)
    (hn : (n:K) ≠ 0) (inj : Function.Injective e)
    (simple : Simple e (fun i => c i.succ.succ))
    (away : ∑ i, c i.succ.succ * (-b) ^ e i ≠ 0) :
    ¬ Collision 0 (horizontal m n e) c b := by
  rintro ⟨k,fld,φ,x,W,l,hx,_,nz,zero,flat⟩
  let G := horizontal m n e
  let z := fun i => if W (G i) = W (G l) then φ (c i) * chi x (G i) else 0
  have time : z 0 = 0 := by
    have h : ∑ i, (G i 2 : k) * z i = 0 := flat 2 (by simp)
    simpa [Fin.sum_univ_succ,G,horizontal,axis] using h
  have y : z (Fin.succ 0) = 0 := by
    have h : ∑ i, (G i 1 : k) * z i = 0 := flat 1 (by simp)
    have non : (n:k) ≠ 0 := by simpa only [map_natCast] using (map_ne_zero φ).mpr hn
    simpa [Fin.sum_univ_succ,G,horizontal,axis,non] using h
  change ∑ i, z i = 0 at zero
  rw [Fin.sum_univ_succ,time,zero_add,Fin.sum_univ_succ,y,zero_add] at zero
  obtain ⟨j,hj⟩ : ∃ j : Fin r, z j.succ.succ ≠ 0 := by
    by_contra! h
    have dead (i) : z i = 0 := Fin.cases time (Fin.cases y h) i
    exact nz (dead l)
  have weight (i : Fin r) (h : z i.succ.succ ≠ 0) :
      (e i : ℤ) * W (axis 0) = W (G l) := by
    by_contra ne
    have bad : W (G i.succ.succ) ≠ W (G l) := by
      change W ((e i : ℤ) • axis 0) ≠ _
      rw [map_smul,smul_eq_mul]
      exact ne
    exact h (ite_eq_right bad)
  have fixed : W (axis 0) = 0 := by
    by_contra nd
    have only (i : Fin r) (ne : i ≠ j) : z i.succ.succ = 0 := by
      by_contra live
      have eq := (weight i live).trans (weight j hj).symm
      exact ne (inj (Int.ofNat_inj.mp (mul_right_cancel₀ nd eq)))
    rw [Fintype.sum_eq_single j only] at zero
    exact hj zero
  have lead : 0 = W (G l) := by simpa only [fixed,mul_zero] using weight j hj
  have val (i : Fin r) : z i.succ.succ = φ (c i.succ.succ) * x 0 ^ e i := by
    have yes : W (G i.succ.succ) = W (G l) := by
      change W ((e i:ℤ) • axis 0) = _
      rw [map_smul,fixed,smul_zero,lead]
    rw [show z i.succ.succ = _ from ite_eq_left yes]
    change φ _ * chi x ((e i:ℤ) • axis 0) = _
    rw [chi_smul,chi_axis,zpow_natCast]
  simp only [val] at zero
  have nx : x 0 ≠ -φ b := by
    intro eq
    rw [eq] at zero
    apply (map_ne_zero φ).mpr away
    simpa only [map_sum,map_mul,map_pow,map_neg] using zero
  have h : ∑ i, (G i 0 : k) * z i = 0 := flat 0 (fun _ => Or.inr nx)
  rw [Fin.sum_univ_succ,time,mul_zero,zero_add,Fin.sum_univ_succ,y,mul_zero,zero_add] at h
  apply simple k φ (x 0) (hx 0) zero
  simpa [val,G,horizontal,axis] using h

def horizontalGraph (m n : ℕ) (e : Fin r → ℕ) (a : Fin r → K) (b c : K) : RingP K :=
  X 2 + (C c * ((X 0 - C b)^m * X 1 ^ n) + ∑ i, C (a i) * (X 0 - C b) ^ e i)

theorem horizontalPivots (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (fit : Fits (dimQ q) (graphP q)) (m n : ℕ) (e : Fin r → ℕ) (a : Fin r → K) (b c : K)
    (hb : b ≠ 0) (hc' : c ≠ 0) (ha : ∀ i, a i ≠ 0)
    (hn : (n:K) ≠ 0) (inj : Function.Injective e) (simple : Simple e a)
    (away : ∑ i, a i * (-b) ^ e i ≠ 0)
    (eq : readP α (graphP q) = horizontalGraph m n e a b c) : Pivots α q [1] := by
  let u := (m:ℤ) • axis (0:Fin 3)
  let v := (n:ℤ) • axis (1:Fin 3)
  let g : Fin (r+2) → K := Fin.cases 1 (Fin.cases c a)
  have gu : 0 ≤ u := smul_nonneg (Int.natCast_nonneg _) (axisNN _)
  have gv : 0 ≤ v := smul_nonneg (Int.natCast_nonneg _) (axisNN _)
  have pow (i : Fin 3) (l : ℕ) :
      R31Newton67.mono (dx 0 b) (down ((l:ℤ) • axis i)) = dx 0 b i ^ l :=
    monAxisPower _ _ _
  have plus : R31Newton67.mono (dx 0 b) (down (u+v)) =
      (X 0 - C b)^m * X 1 ^ n := by
    have h : R31Newton67.mono (dx 0 b) (down (u+v)) =
        R31Newton67.mono (dx 0 b) (down u) * R31Newton67.mono (dx 0 b) (down v) := by
      simp only [R31Newton67.mono,R31Newton67.down,Pi.add_apply,Int.toNat_add (gu _) (gv _),pow_add,
        Finset.prod_mul_distrib]
    rw [h,pow,pow]
    simp [dx]
  by_contra no
  apply noHorizontalCollision m n e g b hn inj simple away
  refine necessary hc fit no 3 hd 0 b hb _ 0 _ _ ?_ ?_ ?_
  · intro i
    exact Fin.cases one_ne_zero (Fin.cases hc' ha) i
  · intro i
    exact Fin.cases (axisNN 2) (Fin.cases (add_nonneg gu gv)
      (fun j => smul_nonneg (Int.natCast_nonneg (e j)) (axisNN 0))) i
  rw [eq,R31Roots72.form,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [horizontal,Fin.cases_zero,Fin.cases_succ,g]
  rw [plus]
  simp only [pow]
  simp [horizontalGraph,dx,R31Newton67.mono_axis]

/-- This implication has only the residual inputs. It can be fed the
original observations without changing their chosen field or solver. -/
def Remaining : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 → ¬ Sq req → ¬ SmallBox req →
    let o := observed req
    letI := o.fld
    Actual o.α (ask a) → readP o.α (ask a).2.2.2.1.1 ≠ 0 →
    (∀ c, readP o.α (graphP (ask a)) = cuspPoly o.K c → Prepared o.α (ask a) c →
      ¬ IsSeed a → ¬ PresentedCusp o.α (ask a) c →
      Pivots o.α (ask a) (pointRows o.K (ask a) c)) ∧
    ((∀ c, readP o.α (graphP (ask a)) ≠ cuspPoly o.K c) → AllCollide o.α (ask a) →
      Pivots o.α (ask a) [1])

theorem reduce (rest : Remaining) : Freeze.Target := by
  intro f a aw st req bad hd ns nb o act nz
  let := o.fld
  let := o.nf
  obtain ⟨first,other⟩ := rest f a aw st req bad hd ns nb act nz
  constructor
  · intro c eq prep
    by_cases hit : PresentedCusp o.α (ask a) c
    · exact cuspPivots o.input hd prep hit
    exact first c eq prep (noSeed req hd act c eq) hit
  intro miss
  change Pivots o.α (ask a) [1]
  by_contra no
  exact no (other miss (necessary o.input.isolated o.input.boundedGraph no))

theorem iffOriginal : Remaining ↔ Guarded @Pivots := by
  refine ⟨fun h => Freeze.exactType.mp (reduce h),?_⟩
  intro full f a aw st req bad hd ns nb o act nz
  let := o.fld
  obtain ⟨first,other⟩ := full f a aw st req bad hd ns nb act nz
  exact ⟨fun c eq prep _ _ => first c eq prep,fun miss _ => other miss⟩

theorem application (rest : Remaining) : Guarded @R31Incidence71.Supply ∧
    Guarded @Incidence ∧ Bounded ∧ Need ∧ SurfaceInput ∧ Outside :=
  Freeze.consumer (reduce rest)

theorem supplyIff : Remaining ↔ Guarded @R31Incidence71.Supply :=
  iffOriginal.trans R31Supply72.Apply.characterization

/-- Compress a single observed chart problem without requiring a global
guard proof. Both branches use the old seven-section theorem. -/
theorem compressAt [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (H : Rows K q) (unit : ∃ a ∈ H, IsUnit (Ideal.Quotient.mk (rel α q) a))
    (piv : Pivots α q H) :
    R31Incidence71.Supply α q H ∧ Incidence α q H ∧
    ∃ G : Rows K q, G.length = 7 ∧ R31Seven70.Output α q H G := by
  have s := build hi.isolated hi.boundedGraph hd (graphOfPivots unit piv)
  have i := R31Incidence71.construction hi hd H s
  exact ⟨s,i,seven hi hd H i⟩

theorem cuspWidth [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3) (c : Bool)
    (prep : Prepared α q c) (data : PresentedCusp α q c) :
    ∃ G : Rows K q, G.length = 7 ∧ R31Seven70.Output α q (pointRows K q c) G ∧
      (tensorRows q (pointRows K q c) G).length * (dimQ q+1) = 112 := by
  obtain ⟨G,len,out⟩ := (compressAt hi hd _ (R31Supply72.Apply.cuspUnit hi.isolated hd c)
    (cuspPivots hi hd prep data)).2.2
  refine ⟨G,len,out,?_⟩
  rw [R31Arrangement68.tensorLength,len,show (pointRows K q c).length = 4 from rfl,hd]

theorem singleWidths [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (miss : ∀ c, readP α (graphP q) ≠ cuspPoly K c) (piv : Pivots α q [1]) :
    R31Incidence71.Supply α q [1] ∧ Incidence α q [1] ∧ Widths α q := by
  obtain ⟨s,incidence,W,len,pow,ex,ord⟩ := compressAt hi hd [1]
    ⟨1,by simp,by rw [map_one];exact isUnit_one⟩ piv
  rw [trivialPrefix] at ex ord
  exact ⟨s,incidence,fun c eq => (miss c eq).elim,
    fun _ => ⟨W,len,pow,ex,ord,by rw [len,hd]⟩⟩

open R31PlaneDriver69 (witness block present6 graph blockPos reading guards)

theorem graphPencil (a : K) : graph a = pencil 2 1 a a := by
  simp [graph,pencil]
  ring

/-- A complete inhabited no-cusp guard and the exact unguarded conclusion
at that observation, for each admissible phase of the live orbit. -/
def PhaseResult (k : ℕ) : Prop :=
  let a := seedState witness k
  Away a ∧ (¬ ∃ j, j ∈ execute silent (serve service) discriminant a) ∧
    ∃ req : Required silent a, Bad req ∧ dimQ (ask a) = 3 ∧ ¬ Sq req ∧ ¬ SmallBox req ∧
      let o := observed req
      letI := o.fld
      Actual o.α (ask a) ∧ readP o.α (ask a).2.2.2.1.1 ≠ 0 ∧
      readP o.α (graphP (ask a)) = graph ((block:o.K)^2) ∧
      (∀ c, readP o.α (graphP (ask a)) ≠ cuspPoly o.K c) ∧
      Pivots o.α (ask a) [1] ∧ R31Incidence71.Supply o.α (ask a) [1] ∧
      Incidence o.α (ask a) [1] ∧ Widths o.α (ask a)

theorem phases (k : ℕ) (hk : k < period56 witness) : PhaseResult k := by
  have req := R31Faces66.requiredPair present6 silent k hk
  let o := observed req
  let := o.fld
  let := o.nf
  obtain ⟨hd,hg⟩ := reading k o.input
  have ha : (block:o.K)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr blockPos.ne')
  have g := guards _ ha
  rw [← hg] at g
  have act := R31Centres67.actual o.input
  have miss := fun c h => Freeze.notCusp _ c (hg.symm.trans h)
  have piv := pencilPivots o.input.isolated hd o.input.boundedGraph 2 1 _ _
    one_ne_zero ha ha (hg.trans (graphPencil _))
  refine ⟨?_,silence req,req,g.1,hd,?_,g.2,act,zeroExcluded hd act g.1,hg,miss,piv,
    singleWidths o.input hd miss piv⟩
  · apply R31Faces66.different o.input
    intro M _
    rw [hg]
    simp only [graph,map_add,map_mul,map_pow,map_sub,eval_C,eval_X,map_one,zero_sub,
      neg_sq,one_pow,mul_one,add_zero]
    intro e
    have he : ((R31PlaneDriver69.block^2+Moving.P*M : ℕ) : o.K) = 0 := by
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,e]; ring
    have ne : 0 < R31PlaneDriver69.block^2+Moving.P*M := Nat.add_pos_left (pow_pos blockPos _) _
    exact (Nat.cast_ne_zero.mpr ne.ne') he
  rintro ⟨_,p,_,hp⟩
  apply g.2
  refine ⟨_,_,_,_,hp.trans (Eq.trans ?_ (nodeBox p 1 1))⟩
  simp [R31Repair67.square,node]

theorem reached : live witness = true ∧ 0 < period56 witness ∧ PhaseResult 0 :=
  ⟨Freeze.legal.1,Freeze.legal.2.1,phases 0 Freeze.legal.2.1⟩

def Endpoint : Prop :=
  R31Tail69.Supply ∧ Bounded ∧ Need ∧ SurfaceInput ∧ Outside ∧
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full

theorem strongest (roots : OnRoots @R31Roots72.Apply.Remaining)
    (children : R31Children72.Residual) (pivots : Remaining)
    (frames : R31Frames72.Construction) (spec : solveSpec) :
    R31Tail69.Supply ∧ Bounded ∧ Need ∧ SurfaceInput ∧ Outside ∧
      SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  R31Frames72.Apply.strongest frames (R31Roots72.Apply.roots roots)
    (R31Children72.split.mp children) (application pivots).1 spec

theorem direct (roots : OnRoots @R31Roots72.Apply.Remaining)
    (children : R31Children72.Residual) (pivots : Remaining)
    (frames : R31Frames72.Construction) (spec : solveSpec) : Endpoint :=
  ⟨R31Frames72.Apply.supply frames,
    R31Children72.Apply.direct (R31Roots72.Apply.roots roots) children
      (application pivots).1 (R31Frames72.Apply.target frames) spec⟩

theorem atPositive (roots : OnRoots @R31Roots72.Apply.Remaining)
    (children : R31Children72.Residual) (pivots : Remaining)
    (frames : R31Frames72.Construction) (f : Solver) (hr : Partrec f)
    (hp : R31Walk57.Positive f) : Endpoint :=
  strongest roots children pivots frames (R31Walk57.positive_iff.mpr ⟨f,hr,hp⟩)

end R31Pivots76.Apply
end
