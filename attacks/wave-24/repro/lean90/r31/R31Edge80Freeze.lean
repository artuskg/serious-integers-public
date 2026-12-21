import R31Installed76Apply

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Edge80
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 hiding axis
open R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Faces66 (Bad)
open R31Repair67 (Sq)
open R31Centres67 (Split)
open R31Image68 R31Histories70 R31Children72 MvPolynomial
open R31Resolve71 (Matches Elsewhere)
open R31Newton67 (Lat axis mono down)
open R31Roots72 (View Transverse monZ form)
open R31Roots72.Apply (Expansion Failure)
open R31Installed76 (Call Derivative Restriction Remains Outstanding Visible Blocked
  Simultaneous Separates)
open scoped Classical

variable {K k : Type} [Field K] [Field k] {r d n : ℕ} {p : Fin d}
  {G : Fin r → Lat d} {B : Fin n → Lat d} {w : Fin n} {a : Fin r → K} {b : K}
  {c : Fin r → ℤ} {δ : ℕ} {S : Finset (Fin r)}

namespace Freeze

/-- Literal copy of the two branches, including the output cut. -/
def Branch (branch : State → State → Poly → Prop) : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve service) discriminant t →
  ∀ j ∈ runOnce f (serve service) discriminant (install (payload t)),
  ∀ i ∈ (Ready.run (planOf j)).2, ∀ b ∈ openState (install (payload (false,i))),
    Away b → (¬ ∃ j', j' ∈ execute f (serve service) discriminant b) →
    ∀ req : Required f b, Bad req → ¬ Sq req → 4 ≤ dimQ (ask b) → ¬ Split req →
      ¬ Matches req → Installed f t j b → 1 < (active b).toFinset.card →
      ¬ Predicts req t j →
      ∀ a q h ret Δ, Call f t j b a q h ret Δ → branch a b ret.1.2 →
        ¬ Visible req a ret.1.2 → Blocked req → ¬ R31Roots72.Display req →
        ¬ R31Roots72.RectCase req → R31Roots72.Apply.Obstruction req → False

def Target : Prop := Remains Derivative ∧ Remains Restriction

theorem locked : Target ↔ Outstanding := Iff.rfl
theorem literal (D : State → State → Poly → Prop) : Branch D ↔ Remains D := Iff.rfl
theorem left (h : Target) : Branch Derivative := h.1
theorem right (h : Target) : Branch Restriction := h.2

def Consumer : Prop :=
  Branch Derivative → Branch Restriction → OnRoots @Elsewhere →
    R31Seven70.Guarded @R31Incidence71.Supply → R31Bridge71.Frames → solveSpec →
    R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
    R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full

theorem joint (e : Branch Derivative) (f : Branch Restriction) :
    R31Children72.Residual ∧ OnChildren @Elsewhere :=
  ⟨R31Installed76.exactSplit.mpr ⟨e,f⟩,R31Installed76.Apply.childIff.mp ⟨e,f⟩⟩

theorem consume : Consumer :=
  fun e f roots supply frames spec =>
    R31Children72.Apply.strongest roots (joint e f).1 supply frames spec

theorem endpoint (h : Target) (roots : OnRoots @Elsewhere)
    (g : R31Seven70.Guarded @R31Incidence71.Supply)
    (frames : R31Bridge71.Frames) (spec : solveSpec) :
    R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
    R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  consume (left h) (right h) roots g frames spec

end Freeze

/-- None denotes the mass row. The shift coordinate has no row. -/
abbrev Row (p : Fin d) := Option {l : Fin d // l ≠ p}

def proj (p : Fin d) (G : Fin r → Lat d) : Matrix (Row p) (Fin r) ℤ :=
  Matrix.of fun l i => l.elim 1 (fun j => G i j.val)

def block (p : Fin d) (G : Fin r → Lat d) (S : Finset (Fin r))
    (τ : ↥S → Row p) : Matrix (↥S) (↥S) ℤ :=
  (proj p G).submatrix τ Subtype.val

def Pivoted (p : Fin d) (G : Fin r → Lat d) (S : Finset (Fin r)) : Prop :=
  ∃ τ : ↥S → Row p, (block p G S τ).det ≠ 0

/-- Extend the integer relation by zero off the indicated support. -/
def Rel (p : Fin d) (G : Fin r → Lat d) (c : Fin r → ℤ) (δ : ℕ) : Prop :=
  (∑ i, c i) = 0 ∧ (∑ i, c i • G i) = (δ:ℤ) • axis p

def Line (p : Fin d) (G : Fin r → Lat d) (S : Finset (Fin r))
    (c : Fin r → ℤ) (δ : ℕ) : Prop :=
  Rel p G c δ ∧ (∀ i, i ∉ S → c i = 0) ∧
    ∃ j ∈ S, c j ≠ 0 ∧ Pivoted p G (S.erase j)

def weight (c : Fin r → ℤ) (x : Fin r → K) : K := ∏ i, x i ^ (c i).toNat

def Balance (a : Fin r → K) (b : K) (c : Fin r → ℤ) (δ : ℕ) : Prop :=
  weight c (fun i => (c i : K)) * weight (-c) a =
    (-b)^δ * weight (-c) (fun i => (c i : K)) * weight c a

def liveSet (z : Fin r → k) := Finset.univ.filter fun i => z i ≠ 0

/-- Z records the zero coordinates of a chart point. -/
def faceSet (V : View p G B w) (Z : Finset (Fin d)) : Finset (Fin r) :=
  Finset.univ.filter fun i => ∀ l ∈ Z, V.N (G i - G V.lead) l = 0

def FailsAt (V : View p G B w) (a : Fin r → K) (b : K)
    (ρ : Small K d →+* k) : Prop :=
  V.terms a ρ V.lead ≠ 0 ∧ (∑ i, V.terms a ρ i) = 0 ∧
    ∀ l : Fin d, (l = p → ρ (V.bin b) ≠ 0) →
      ∑ i, (G i l : k) * V.terms a ρ i = 0

def Safe (p : Fin d) (G : Fin r → Lat d) (a : Fin r → K) (b : K)
    (S : Finset (Fin r)) : Prop :=
  Pivoted p G S ∨ ∃ c δ, Line p G S c δ ∧ ¬ Balance a b c δ

def Screen (p : Fin d) (G : Fin r → Lat d) (a : Fin r → K) (b : K) : Prop :=
  Separates p G ∨ Safe p G a b Finset.univ ∨
    ∀ {n : ℕ} {B : Fin n → Lat d} {w : Fin n} (V : View p G B w)
      (Z : Finset (Fin d)), Safe p G a b (faceSet V Z)

namespace Freeze
def Comparison : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {d r : ℕ} (p : Fin d) (G : Fin r → Lat d)
    (a : Fin r → K) (b : K), b ≠ 0 → (∀ i, a i ≠ 0) →
      (Separates p G → Screen p G a b) ∧ (Screen p G a b → Transverse p G a b)

def RelationClaim : Prop :=
  ∀ {K k : Type} [Field K] [CharZero K] [Field k] {r d n : ℕ} {p : Fin d}
    {G : Fin r → Lat d} {B : Fin n → Lat d} {w : Fin n} (V : View p G B w)
    (a : Fin r → K) (b : K) (ρ : Small K d →+* k) (c : Fin r → ℤ) (δ : ℕ),
    b ≠ 0 → (∀ i, a i ≠ 0) → FailsAt V a b ρ →
    Line p G (liveSet (V.terms a ρ)) c δ →
    (∃ scale : k, scale ≠ 0 ∧ ∀ i, V.terms a ρ i = scale * (c i : k)) ∧ Balance a b c δ

def UseClaim : Prop :=
  ∀ {f : Solver} {s : State}, Partrec f → Positive f → ∀ req : Required f s,
    let o := observed req
    letI := o.fld
    ∀ {r : ℕ} (_ : Fin r) (p : Fin (dimQ (ask s))) (u : o.K)
      (G : Fin r → Lat (dimQ (ask s))) (a : Fin r → o.K) (m : ℕ),
      u ≠ 0 → Expansion (readP o.α (graphP (ask s))) p u G a m → Screen p G a u →
      Simultaneous req ∧ AtResolution req ∧
        ∃ j', j' ∈ execute f (serve service) discriminant s

/-- A primitive one-relation control on a translated univariate expansion. -/
def pairG : Fin 2 → Lat 1 := ![fun _ => 2,fun _ => 0]
def pairC : Fin 2 → ℤ := ![1,-1]
def plusA : Fin 2 → ℚ := ![1,1]
def minusA : Fin 2 → ℚ := ![1,-1]

theorem collision :
    (∀ l : Row (0 : Fin 1), proj 0 pairG l 0 = proj 0 pairG l 1) ∧
    pairG 0 0 ≠ pairG 1 0 ∧ pairC 0 = 1 ∧
    Line 0 pairG Finset.univ pairC 2 ∧ ¬ Separates 0 pairG := by
  refine ⟨?_,by decide,rfl,?_,?_⟩
  · rintro (_|⟨l,hl⟩)
    · rfl
    exact (hl (Subsingleton.elim _ _)).elim
  · refine ⟨⟨by norm_num [pairC,Fin.sum_univ_two],?_⟩,by simp,0,
      Finset.mem_univ _,by norm_num [pairC],fun _ => none,?_⟩
    · funext l
      fin_cases l
      norm_num [pairC,pairG,axis,Fin.sum_univ_two]
    let S := (Finset.univ : Finset (Fin 2)).erase 0
    have e : block 0 pairG S (fun _ => none) = 1 := by
      ext i j
      have only (x : ↥S) : x.val = 1 := by
        have n := (Finset.mem_erase.mp x.property).1
        omega
      have same : i = j := Subtype.ext ((only i).trans (only j).symm)
      subst j
      rw [Matrix.one_apply_eq]
      rfl
    rw [e,Matrix.det_one]
    exact one_ne_zero
  intro h
  obtain ⟨u,m,v,hm,hv,eq⟩ := h 0
  have x := eq 0
  have y := eq 1
  norm_num [Fin.sum_univ_one,hv] at x y
  omega

theorem signs :
    weight pairC (fun i => (pairC i : ℚ)) * weight (-pairC) plusA = 1 ∧
    (-(1:ℚ))^2 * weight (-pairC) (fun i => (pairC i : ℚ)) * weight pairC plusA = -1 ∧
    ¬ Balance plusA 1 pairC 2 ∧ Balance minusA 1 pairC 2 := by
  norm_num [Balance,weight,Fin.prod_univ_two,pairC,plusA,minusA]

theorem legal :
    Expansion (form 0 1 pairG plusA) 0 1 pairG plusA 2 ∧
    Screen 0 pairG plusA 1 ∧ ¬ Separates 0 pairG := by
  refine ⟨⟨?_,?_,?_,?_,rfl⟩,.inr (.inl (.inr ⟨pairC,2,collision.2.2.2.1,
    signs.2.2.1⟩)),collision.2.2.2.2⟩
  · intro i j e
    have := congrFun e 0
    fin_cases i <;> fin_cases j <;> norm_num [pairG] at *
  · intro i
    fin_cases i <;> norm_num [plusA]
  · intro i l
    fin_cases i <;> norm_num [pairG]
  intro i
  fin_cases i <;> norm_num [pairG,Fin.sum_univ_one]

/-- The entire view is given, including the vertex, adjacent row, anchor
and convex witness. The two tests below use different chart points. -/
def pairB : Fin 2 → Lat 1 := ![0,axis 0]
def chart : View 0 pairG pairB 0 where
  N := LinearEquiv.refl ℤ _
  vertex := 0
  neighbor := fun _ => 1
  row := by
    intro j l
    fin_cases j <;> fin_cases l <;> norm_num [pairB,axis]
  step := by
    intro i
    fin_cases i
    simp [pairB]
  lead := 1
  face := by
    intro i l
    fin_cases i <;> norm_num [pairG]
  anchor := 0
  low := by
    intro j l
    fin_cases j <;> fin_cases l <;> norm_num [R31Roots72.col,axis]
    exact (show (0:ℤ) ≤ 1 by decide)
  sign := .inl (R31Roots72.axisNN _)
  den := 1
  u := ![1,0]
  positive := by decide
  mass := by decide
  hot := by decide
  convex := by simp [Fin.sum_univ_two,pairB]

def point (x : ℚ) : Small ℚ 1 →+* ℚ := eval (fun _ => x)

theorem coordinates :
    chart.terms minusA (point (-1)) 0 = 1 ∧ chart.terms minusA (point (-1)) 1 = -1 ∧
    point (-1) (chart.bin (1:ℚ)) = 0 ∧
    chart.terms minusA (point 0) 0 = 0 ∧ chart.terms minusA (point 0) 1 = -1 := by
  have h : 0 ≤ chart.N (axis 0) := R31Roots72.axisNN _
  rw [View.bin,ite_eq_left h]
  norm_num [View.terms,chart,point,pairG,minusA,monZ,mono,R31Newton67.down,axis,Fin.prod_univ_one]

theorem excluded :
    Balance minusA 1 pairC 2 ∧ FailsAt chart minusA 1 (point (-1)) ∧
    Failure chart minusA 1 ∧ ¬ Transverse 0 pairG minusA 1 := by
  obtain ⟨x,y,z,_⟩ := coordinates
  have h : FailsAt chart minusA 1 (point (-1)) := by
    refine ⟨?_,?_,?_⟩
    · change chart.terms minusA (point (-1)) 1 ≠ 0
      norm_num [y]
    · rw [Fin.sum_univ_two,x,y]
      norm_num
    intro l ok
    exact (ok (Subsingleton.elim _ _) z).elim
  have hf : Failure chart minusA 1 := ⟨ℚ,inferInstance,point (-1),h⟩
  exact ⟨signs.2.2.2,h,hf,fun test =>
    (R31Roots72.Apply.failure_iff chart minusA
      (by intro i; fin_cases i <;> norm_num [minusA]) 1).mp hf (test chart)⟩

theorem boundary :
    liveSet (chart.terms minusA (point 0)) = {1} ∧
    liveSet (chart.terms minusA (point (-1))) = Finset.univ := by
  obtain ⟨x,y,_,u,v⟩ := coordinates
  constructor <;> ext i <;> fin_cases i <;> norm_num [liveSet,x,y,u,v]

/-- Three distinct exponents have the same projection. The parametrization
and its inverse give exactly two rational kernel parameters. -/
def triple : Fin 3 → Lat 1 := ![fun _ => 0,fun _ => 1,fun _ => 2]
def tripleC : Fin 3 → ℤ := ![1,-2,1]

theorem nullityTwo :
    (∀ l : Row (0:Fin 1), ∀ i, proj 0 triple l i = 1) ∧
    (∀ z : Fin 3 → ℚ, (∑ i, z i) = 0 ↔ z = ![z 0,z 1,-z 0-z 1]) ∧
    Function.Injective (fun v : ℚ × ℚ => ![v.1,v.2,-v.1-v.2]) ∧
    Rel 0 triple tripleC 0 ∧ (∀ i, tripleC i ≠ 0) ∧
    Balance (fun i => (tripleC i : ℚ)) 1 tripleC 0 ∧
    (∃ u : Fin 3 → ℤ, (∑ i, u i) = 0 ∧ u 0 ≠ 0 ∧ u 2 = 0) := by
  refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_,![1,-1,0],?_,by decide,rfl⟩
  · rintro (_|⟨l,hl⟩) i
    · rfl
    exact (hl (Subsingleton.elim _ _)).elim
  · intro z
    rw [Fin.sum_univ_three]
    constructor
    · intro h
      funext i
      fin_cases i
      · rfl
      · rfl
      change z 2 = -z 0 - z 1
      linear_combination h
    intro h
    have e : z 2 = -z 0 - z 1 := congrFun h 2
    rw [e]
    ring
  · intro x y h
    exact Prod.ext (congrFun h 0) (congrFun h 1)
  · norm_num [Fin.sum_univ_three,tripleC]
  · funext i
    norm_num [Fin.sum_univ_three,tripleC,triple]
  · intro i
    fin_cases i <;> norm_num [tripleC]
  · unfold Balance
    rw [pow_zero,one_mul,mul_comm]
  norm_num [Fin.sum_univ_three]

/-- Here even the shift moment vanishes, although the binomial does not.
No proper subcircuit can carry all three evaluations. -/
def tripleChart : View 0 triple pairB 0 where
  N := chart.N
  vertex := chart.vertex
  neighbor := chart.neighbor
  row := chart.row
  step := chart.step
  lead := 0
  face := by
    intro i l
    fin_cases i <;> norm_num [chart,triple]
  anchor := chart.anchor
  low := chart.low
  sign := chart.sign
  den := chart.den
  u := chart.u
  positive := chart.positive
  mass := chart.mass
  hot := chart.hot
  convex := chart.convex

def tripleA : Fin 3 → ℚ := fun i => tripleC i

theorem highFailure :
    Expansion (form 0 1 triple tripleA) 0 1 triple tripleA 2 ∧
    FailsAt tripleChart tripleA 1 (point 1) ∧
    point 1 (tripleChart.bin (1:ℚ)) = 2 ∧
    tripleChart.terms tripleA (point 1) = ![1,-2,1] ∧
    (∀ (v : Fin 3 → ℤ) (u : ℚ), (∃ i, v i = 0) →
      ¬ ∀ i, tripleChart.terms tripleA (point 1) i = u * (v i : ℚ)) := by
  have eq : tripleChart.terms tripleA (point 1) = ![1,-2,1] := by
    funext i
    fin_cases i <;> norm_num [View.terms,tripleChart,chart,point,tripleA,tripleC,
      triple,monZ,mono,R31Newton67.down,Fin.prod_univ_one]
  refine ⟨⟨?_,?_,?_,?_,rfl⟩,⟨?_,?_,?_⟩,?_,eq,?_⟩
  · intro i j e
    have h := congrFun e 0
    fin_cases i <;> fin_cases j <;> norm_num [triple] at *
  · intro i
    fin_cases i <;> norm_num [tripleA,tripleC]
  · intro i l
    fin_cases i <;> norm_num [triple]
  · intro i
    fin_cases i <;> norm_num [triple,Fin.sum_univ_one]
  · rw [eq]
    exact (one_ne_zero : (1:ℚ) ≠ 0)
  · rw [eq,Fin.sum_univ_three]
    norm_num
  · intro l _
    rw [eq,Fin.sum_univ_three]
    norm_num [triple]
  · have h : 0 ≤ tripleChart.N (axis 0) := R31Roots72.axisNN _
    rw [View.bin,ite_eq_left h]
    norm_num [tripleChart,chart,point,monZ,mono,R31Newton67.down,axis,Fin.prod_univ_one]
  rintro v u ⟨i,hi⟩ h
  have he := h i
  rw [eq,hi,Int.cast_zero,mul_zero] at he
  fin_cases i <;> norm_num at he

open R31Children72.Freeze (child code step)
open R31Installed76.Freeze (damaged child3 parent3)

theorem noDimensionDescent :
    ∃ c : FieldCode, Isolates c 0 ∧ code c ∈ (Ready.run (planOf (step c))).2 ∧
      child c ∈ openState (install (payload (false,code c))) ∧
      Track (Example.parent c) (child c) [] ∧ Derivative (Example.parent c) (child c) [] ∧
      dimQ (ask (child c)) = 4 ∧ ¬ dimQ (ask (child c)) < dimQ (ask (Example.parent c)) := by
  obtain ⟨c,hc,mem,op,tr,x,y,_,dim⟩ := R31Installed76.Freeze.legal
  have e := Example.edge c
  have same : dimQ (ask (child c)) = dimQ (ask (Example.parent c)) := congrArg (·+2) e.1
  exact ⟨c,hc,mem,op,tr,⟨e,same,by rw [x,y]; decide⟩,dim,not_lt_of_ge same.ge⟩

theorem wrongOrigin :
    ∃ c : FieldCode, Isolates c 0 ∧ Track (Example.parent c) (child c) [] ∧
      fieldQ (ask (damaged c)) = fieldQ (ask (Example.parent c)) ∧
      Euler (Example.parent c) (damaged c) ∧
      (damaged c).2.2.1 ≠ (Example.parent c).2.2.1 ∧
      ¬ Track (Example.parent c) (damaged c) [] := by
  obtain ⟨c,hc,field,e,bad,_⟩ := R31Installed76.Freeze.near
  exact ⟨c,hc,⟨rfl,rfl,.inl (Example.edge c)⟩,field,e,bad,fun tr => bad tr.2.1⟩

/-- Reading the first generator and using the selected archimedean place
gives an arithmetic exclusion independently of any path. -/
theorem normExclusion (s : State) (arch : s.2.2.2.1.1 = true)
    (gen : s.2.2.2.2.1 = [intF 2,intF 3,intF 5]) : ¬ Observed s none := by
  rintro ⟨K,fld,nf,σ,α,ζ,c,o,n,amb,V,v,p,d,G,r,g,fixd,hx,_⟩
  obtain ⟨_,_,_,_,_,based,_,_,_,_,unit⟩ := hx
  rw [gen] at based
  have len : 3 = r := based.1
  let i : Fin r := ⟨0,by omega⟩
  have hr : Reads ζ (intF 2) (σ (g i : K)) := based.2 i
  have val : σ (g i : K) = 2 := by
    have he := mul_right_cancel₀ hr.1 (hr.2.symm.trans (readInt (z := ζ) 2).2)
    simpa using he
  have h := unit i
  rw [R31Walk57.target,arch,Bool.cond_true,fixd.2.2.2.1] at h
  change ‖σ (g i : K)‖ = 1 at h
  rw [val] at h
  norm_num at h

theorem mixedBill (c : FieldCode) :
    Track (parent3 c) (child3 c) [] ∧
    (∀ f, ¬ Required f (parent3 c)) ∧ (∀ f, ¬ Required f (child3 c)) :=
  ⟨(R31Installed76.Freeze.dimension c).2.2.1,
    fun _ h => normExclusion _ rfl rfl h.2.2,fun _ h => normExclusion _ rfl rfl h.2.2⟩

#check (literal : ∀ D, Branch D ↔ Remains D)
#check (locked : Target ↔ Outstanding)
#check (left : Outstanding → Remains Derivative)
#check (right : Outstanding → Remains Restriction)
#check (joint : Remains Derivative → Remains Restriction →
  R31Children72.Residual ∧ OnChildren @Elsewhere)
#check (consume : Consumer)
#check (R31Installed76.exactSplit : R31Children72.Residual ↔ Target)
#check (R31Installed76.Apply.childIff : Target ↔ OnChildren @Elsewhere)
#check (R31Children72.Apply.strongest : R31Children72.Apply.Final)
#check (R31Roots72.Apply.failure_iff)
#check (R31Roots72.system)
#check (R31Installed76.transverse)
#check (R31Installed76.advances)
#check (R31Children72.succeeds)

#print Target
#print Branch
#print R31Installed76.Remains
#print R31Installed76.Derivative
#print R31Installed76.Restriction
#print R31Installed76.Call
#print RelationClaim
#print Comparison
#print UseClaim
set_option pp.proofs true
#check literal
#print literal
#print axioms literal
#check locked
#print locked
#print axioms locked
#check left
#print left
#print axioms left
#check right
#print right
#print axioms right
#check joint
#print joint
#print axioms joint
#check consume
#print consume
#print axioms consume
#check endpoint
#print endpoint
#print axioms endpoint
#check collision
#print collision
#print axioms collision
#check signs
#print signs
#print axioms signs
#check legal
#print legal
#print axioms legal
#check coordinates
#print coordinates
#print axioms coordinates
#check excluded
#print excluded
#print axioms excluded
#check boundary
#print boundary
#print axioms boundary
#check nullityTwo
#print nullityTwo
#print axioms nullityTwo
#check noDimensionDescent
#print noDimensionDescent
#print axioms noDimensionDescent
#check wrongOrigin
#print wrongOrigin
#print axioms wrongOrigin
#check normExclusion
#print normExclusion
#print axioms normExclusion
#check mixedBill
#print mixedBill
#print axioms mixedBill
#check highFailure
#print highFailure
#print axioms highFailure
end Freeze
end R31Edge80
end
