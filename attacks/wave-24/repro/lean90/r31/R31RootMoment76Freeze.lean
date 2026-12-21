import R31Roots72Apply
import R31Children72Apply
import R31Supply72Apply
import R31Frames72Apply

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31RootMoment76.Freeze
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Image68 R31Model69 R31Histories70 R31Resolve71
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Repair67 (Sq)
open R31Centres67 (Split)
open R31Newton67 (Lat axis mono down)
open R31Roots72
open R31Roots72.Apply (Obstruction Failure)

/-- All guards in the order of the dispatched request. -/
def Target : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ (d : Datum) (k : ℕ), live d = true → k < period56 d → Away (seedState d k) →
    (¬ ∃ j, j ∈ execute f (serve service) discriminant (seedState d k)) →
    ∀ req : Required f (seedState d k), Bad req → ¬ Sq req →
      4 ≤ dimQ (ask (seedState d k)) → ¬ Split req → ¬ Matches req →
      Reflected req → ¬ PowerCase req → ¬ RectCase req → ¬ Display req →
      Obstruction req →
        @Resolved (observed req).K (observed req).fld (observed req).α (ask (seedState d k))

theorem locked : Target ↔ OnRoots @R31Roots72.Apply.Remaining := Iff.rfl

def Result : Prop :=
  R31Tail69.Supply ∧ R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
    R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full

def Consumer : Prop :=
  Target → R31Children72.Residual → R31Seven70.Guarded @R31Supply72.Apply.Pivots →
    R31Frames72.Construction → solveSpec → Result

theorem consume (r : Target) (c : R31Children72.Residual)
    (g : R31Seven70.Guarded @R31Supply72.Apply.Pivots) (h : R31Frames72.Construction)
    (s : solveSpec) : Result :=
  R31Frames72.Apply.strongest h (R31Roots72.Apply.iffOriginal.mp (locked.mp r))
    (R31Children72.split.mp c) (R31Supply72.Apply.characterization.mp g) s

theorem original (r : Target) (c : OnChildren @Elsewhere)
    (g : R31Seven70.Guarded @R31Incidence71.Supply) (h : R31Bridge71.Frames)
    (s : solveSpec) : R31Roots72.Freeze.Result :=
  R31Roots72.Freeze.consume (R31Roots72.Apply.iffOriginal.mp (locked.mp r)) c g h s

/- The new coefficient test is over the one actual complex embedding.
One phase and one complementary exponent must work at every specialization. -/
open scoped ComplexConjugate
def Mirror (T k : ℕ) (P : RingP ℂ) : Prop :=
  ∃ (D : R31Faces66.Power) (u : ℂ), D ≠ 0 ∧ u ^ T = 1 ∧ ‖u‖ = 1 ∧
    ∀ v, (∃ n, (Seed.slice n P).coeff v ≠ 0) →
      ∃ w, v + w = D ∧ ∀ n,
        (Seed.slice n P).coeff w = u ^ k * conj ((Seed.slice n P).coeff v)

def Balanced (T k : ℕ) (a : Fin 5 → ℂ) (b : ℂ) : Prop :=
  conj b = b ∧ ∃ u : ℂ, u ^ T = 1 ∧ ‖u‖ = 1 ∧
    a 1 = u ^ k * conj (a 0) ∧ a 3 = u ^ k * conj (a 2)

def Gate (m : ℕ) (a : Fin 5 → ℚ) (b : ℚ) :=
  0 < m ∧ (∀ i, a i ≠ 0) ∧ b ≠ 0

def weight (m : ℕ) (a : Fin 5 → ℚ) (b : ℚ) := a 0 * a 1 * (-b)^(2*m)
def a (K : Type) [Field K] : Fin 5 → K := ![1,1,-1,-1,1]
def skew (K : Type) [Field K] : Fin 5 → K := ![1,4,-2,-2,1]

theorem aNZ (i) : a ℚ i ≠ 0 := by fin_cases i <;> norm_num [a]

theorem reflected (b : ℚ) :
    Seed.Paired (MvPolynomial.map (algebraMap ℚ ℂ) (rectangle 1 (a ℚ) b)) ∧
    rectangle 1 (a ℚ) b ≠ 0 := by
  constructor
  · rw [show MvPolynomial.map (algebraMap ℚ ℂ) (rectangle 1 (a ℚ) b) =
        rectangle 1 (a ℂ) (algebraMap ℚ ℂ b) by simp [rectangle,a]]
    exact Seed.rectanglePaired 1 _ (by intro i; fin_cases i <;> norm_num [a]) _
  intro h
  have e := congrArg (pderiv (3 : ℕ)) h
  norm_num [rectangle,a,pderiv_mul] at e

def Legal : Prop :=
  Gate 1 (a ℚ) 2 ∧ weight 1 (a ℚ) 2 > a ℚ 2 * a ℚ 3 ∧
    Gate 1 (a ℚ) (1/2) ∧ weight 1 (a ℚ) (1/2) < a ℚ 2 * a ℚ 3 ∧
    ∀ b ∈ ([2,1/2] : List ℚ),
      Seed.Paired (MvPolynomial.map (algebraMap ℚ ℂ) (rectangle 1 (a ℚ) b)) ∧
      rectangle 1 (a ℚ) b ≠ 0 ∧ Transverse 0 (rectExp 1) (a ℚ) b

theorem legal : Legal := by
  refine ⟨⟨by decide,aNZ,by norm_num⟩,by norm_num [weight,a],
    ⟨by decide,aNZ,by norm_num⟩,by norm_num [weight,a],fun b hb =>
    ⟨(reflected b).1,(reflected b).2,rectTest 1 (by decide) _ aNZ b ?_⟩⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl <;> norm_num [a]

def Near : Prop :=
  ¬ Gate 1 (a ℚ) 0 ∧ ¬ Gate 0 (a ℚ) 1 ∧
    (weight 1 (a ℚ) 0 ≠ a ℚ 2 * a ℚ 3) ∧
    Gate 1 (skew ℚ) 1 ∧ weight 1 (skew ℚ) 1 = skew ℚ 2 * skew ℚ 3 ∧
    Seed.Paired (rectangle 1 (skew ℂ) 1) ∧
    (∀ T k, ¬ Balanced T k (skew ℂ) 1)

theorem near : Near := by
  refine ⟨fun h => h.2.2 rfl,fun h => (lt_irrefl _ h.1),by norm_num [weight,a],
    ⟨by decide,by intro i; fin_cases i <;> norm_num [skew],one_ne_zero⟩,
    by norm_num [weight,skew],Seed.rectanglePaired 1 _ (by intro i; fin_cases i <;> norm_num [skew]) 1,?_⟩
  rintro T k ⟨_,u,_,hu,h,_⟩
  have eq := congrArg norm h
  norm_num [skew,norm_mul,norm_pow,hu] at eq

/-- The shear gives an integral basis with inverse obtained by subtraction. -/
def N : R31Fan67.Iso 4 where
  toFun x := ![x 0+x 1+x 2+x 3,x 1,x 2,x 3]
  invFun x := ![x 0-x 1-x 2-x 3,x 1,x 2,x 3]
  left_inv x := by ext i; fin_cases i <;> simp; ring
  right_inv x := by ext i; fin_cases i <;> simp; ring
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp; ring

def rows5 : Fin 5 → Lat 4 := ![axis 0,axis 0 + axis 0,axis 1,axis 2,axis 3]

def V : View 0 (rectExp 1) rows5 0 where
  N := N
  vertex := 0
  neighbor := Fin.succ
  row := by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  step := by intro i; funext j; fin_cases i <;> fin_cases j <;> decide +kernel
  lead := 0
  face := by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  anchor := 0
  low := by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  sign := Or.inl (by intro i; fin_cases i <;> decide +kernel)
  den := 1
  u := ![1,0,0,0,0]
  positive := by decide
  mass := by simp [Fin.sum_univ_succ]
  hot := by decide
  convex := by simp [Fin.sum_univ_succ]

def point : Small ℚ 4 →+* ℚ := MvPolynomial.eval ![-1,1,1,0]

theorem chart :
    (∀ i, V.terms (a ℚ) point i = (![1,1,-1,-1,0] : Fin 5 → ℚ) i) ∧
    point (V.bin 1) = 0 ∧ point (V.bin 2) ≠ 0 := by
  have pos : 0 ≤ V.N (axis 0) := by intro i; fin_cases i <;> decide +kernel
  have t (i : Fin 5) :
      V.terms (a ℚ) point i = (![1,1,-1,-1,0] : Fin 5 → ℚ) i := by
    let e := (![![0,0,0,0],![2,1,1,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]] :
      Fin 5 → Fin 4 → ℕ)
    have H : down (V.N (rectExp 1 i - rectExp 1 V.lead)) = e i := by
      funext j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [View.terms,monZ,H]
    fin_cases i <;> norm_num [point,mono,Fin.prod_univ_succ,e,a]
  have h : down (V.N (axis 0)) = (![1,0,0,0] : Fin 4 → ℕ) := by
    funext i; fin_cases i <;> decide +kernel
  exact ⟨t,by norm_num [View.bin,pos,monZ,h,point,mono,Fin.prod_univ_succ],
    by norm_num [View.bin,pos,monZ,h,point,mono,Fin.prod_univ_succ]⟩

def M (c : Fin 5 → ℚ) (l : Fin 4) := ∑ i, (rectExp 1 i l : ℚ) * V.terms c point i

def Boundary : Prop :=
  Gate 1 (a ℚ) 1 ∧ weight 1 (a ℚ) 1 = a ℚ 2 * a ℚ 3 ∧
  Seed.Paired (MvPolynomial.map (algebraMap ℚ ℂ) (rectangle 1 (a ℚ) 1)) ∧
  rectangle 1 (a ℚ) 1 ≠ 0 ∧ (∀ T k, Balanced T k (a ℂ) 1) ∧
  V.terms (a ℚ) point V.lead ≠ 0 ∧ (∑ i, V.terms (a ℚ) point i) = 0 ∧
  point (V.bin 1) = 0 ∧ M (a ℚ) 0 = 2 ∧
  (∀ l, (l = 0 → point (V.bin 1) ≠ 0) → M (a ℚ) l = 0) ∧
  Failure V (a ℚ) 1 ∧ ¬ V.Test (a ℚ) 1 ∧
  point (V.bin 2) ≠ 0 ∧ ¬ Failure V (a ℚ) 2

theorem boundary : Boundary := by
  obtain ⟨t,z,nz⟩ := chart
  have lead := V.leadTerm _ aNZ point
  have sum : (∑ i, V.terms (a ℚ) point i) = 0 := by norm_num [Fin.sum_univ_succ,t]
  have mom (l : Fin 4) : M (a ℚ) l = if l = 0 then 2 else 0 := by
    fin_cases l <;> norm_num [M,Fin.sum_univ_succ,t,rectExp,axis,Pi.single_apply]
  have no (l : Fin 4) (h : l = 0 → point (V.bin 1) ≠ 0) : M (a ℚ) l = 0 :=
    (mom l).trans (ite_eq_right (fun e => h e z))
  have fail : Failure V (a ℚ) 1 := ⟨ℚ,inferInstance,point,lead,sum,no⟩
  refine ⟨⟨by decide,aNZ,one_ne_zero⟩,by norm_num [weight,a],(reflected 1).1,(reflected 1).2,
    fun T k => ⟨by simp,1,by simp,by simp,by simp [a],by simp [a]⟩,
    lead,sum,z,by rw [mom,ite_eq_left rfl],no,fail,(R31Roots72.Apply.failure_iff V _ aNZ 1).mp fail,
    nz,?_⟩
  exact fun f => (R31Roots72.Apply.failure_iff V _ aNZ 2).mp f ((legal.2.2.2.2 2 (by simp)).2.2 V)

/-- Only the leading coefficient is removed. At the origin all other terms
vanish. A test omitting the leading condition would accept this residue. -/
def missing : Fin 5 → ℚ := ![0,1,-1,-1,1]
def origin : Small ℚ 4 →+* ℚ := MvPolynomial.eval 0

theorem zeroLead :
    (∀ i, i ≠ V.lead → missing i ≠ 0) ∧ V.terms missing origin V.lead = 0 ∧
    (∑ i, V.terms missing origin i) = 0 ∧
    (∀ l : Fin 4, (∑ i, (rectExp 1 i l : ℚ) * V.terms missing origin i) = 0) ∧
    ¬ Failure V missing 1 := by
  have van (i : Fin 5) : V.terms missing origin i = 0 := by
    let e := (![![0,0,0,0],![2,1,1,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]] :
      Fin 5 → Fin 4 → ℕ)
    have H : down (V.N (rectExp 1 i - rectExp 1 V.lead)) = e i := by
      funext j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [View.terms,monZ,H]
    fin_cases i <;> norm_num [origin,mono,Fin.prod_univ_succ,e,missing]
  refine ⟨?_,van _,by simp [van],fun _ => by simp [van],?_⟩
  · change ∀ i, i ≠ 0 → missing i ≠ 0
    intro i; fin_cases i <;> norm_num [missing]
  rintro ⟨k,fld,ρ,ne,_⟩
  apply ne
  change ρ (C (missing 0) * _) = 0
  simp [missing]

/-- The live witness exercises the source and the strict phase cut.
Its dimension is three, so it cannot witness the high residual. -/
theorem liveBoundary :
    let d := R31Faces66.fixed
    live d = true ∧ 0 < period56 d ∧
      (∀ f, Required f (seedState d 0) ∧ Away (seedState d 0) ∧
        ∀ req : Required f (seedState d 0),
          let o := observed req
          letI := o.fld
          let q := ask (seedState d 0)
          dimQ q = 3 ∧ ¬ 4 ≤ dimQ q ∧ R31Atlas59.readP o.α (graphP q) = ((1 : RingP o.K) + (MvPolynomial.X (1:ℕ) : RingP o.K) + (MvPolynomial.X (2:ℕ) : RingP o.K))) ∧
      ¬ period56 d < period56 d := by
  obtain ⟨hl,ph,obs,_⟩ := R31Roots72.Freeze.phase
  refine ⟨hl,ph,fun f => ⟨(obs f).1,(obs f).2,?_⟩,lt_irrefl _⟩
  intro req o
  let := o.fld
  let := o.nf
  obtain ⟨hd,eq,_⟩ := R31Faces66.fixedRead 0 o.input
  exact ⟨hd,by rw [hd]; decide,eq⟩

#check (consume : Consumer)
#check (locked : Target ↔ R31Image68.Freeze.RootsLiteral @R31Roots72.Apply.Remaining)
end R31RootMoment76.Freeze
end
