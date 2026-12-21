import R31NewtonJoin68
import R31FanFreeze67
import R31Fan67
import R31Newton67
import R31Centres67
import R31Repair67

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66

open R31Repair67 (AtRoots AtChildren AtImage Sq sqHere)
open R31Centres67 (Split actual)
namespace R31Apply68

/-! Keep the two event telescopes independent, through the same observation. -/

theorem reduced :
    (Roots ↔ AtRoots @Here) ∧ (Children ↔ AtChildren @Here) ∧
    (AtRoots @AtImage → Roots) ∧ (AtChildren @AtImage → Children) :=
  R31Repair67.reduction R31NewtonJoin68.newton

theorem application (roots : AtRoots @AtImage) (children : AtChildren @AtImage)
    (hs : solveSpec) : R31ShiftFreeze66.Full :=
  R31Repair67.application R31NewtonJoin68.newton roots children hs

theorem statementOfImages (roots : AtRoots @AtImage) (children : AtChildren @AtImage)
    (hs : solveSpec) : SkolemPositivity.Statement :=
  (application roots children hs).1.2.2.2

theorem imageUse (roots : AtRoots @AtImage) (children : AtChildren @AtImage)
    (hs : solveSpec) : SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  let h := application roots children hs
  ⟨h.1.2.2.2,h⟩

theorem hereUse (roots : AtRoots @Here) (children : AtChildren @Here)
    (hs : solveSpec) : SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  let h := R31Shift66.application (reduced.1.mpr roots) (reduced.2.1.mpr children) hs
  ⟨h.1.2.2.2,h⟩

def Box {K : Type} [Field K] (g : RingP K) : Prop :=
  ∃ a b c d : K, g = C a + C b * X 0 + C c * X 1 + C d * (X 0 * X 1) + X 2

def InBox {f : Solver} {a : State} (req : Required f a) : Prop :=
  let r := observed req
  letI := r.fld
  dimQ (ask a) = 3 ∧ Box (readP r.α (graphP (ask a)))

def neighbor := dataOf Moving.coeffs (Moving.seq 1 2) 0

def Plane {f : Solver} {a : State} (req : Required f a) : Prop :=
  dimQ (ask a) = 3 → Here req
def SplitHigh {f : Solver} {a : State} (req : Required f a) : Prop :=
  4 ≤ dimQ (ask a) → R31Centres67.Split req → Here req
def OtherHigh {f : Solver} {a : State} (req : Required f a) : Prop :=
  4 ≤ dimQ (ask a) → ¬ R31Centres67.Split req → Here req
def Beyond {f : Solver} {a : State} (req : Required f a) : Prop :=
  ¬ InBox req → Here req

section Cases
variable {f : Solver} {a : State}

theorem classify (req : Required f a) (d : Plane req) (s : SplitHigh req)
    (n : OtherHigh req) : Here req := by
  let r := observed req
  let := r.fld
  let := r.nf
  have lo := (actual r.input).1
  by_cases hd : dimQ (ask a) = 3
  · exact d hd
  by_cases split : Split req
  · exact s (by omega) split
  exact n (by omega) split

theorem rootCases : Roots ↔ AtRoots @Plane ∧ AtRoots @SplitHigh ∧ AtRoots @OtherHigh := by
  constructor
  · intro h
    exact ⟨fun f hf hp d k hl hk aw st r _ _ _ => h f hf hp d k hl hk aw st r,
      fun f hf hp d k hl hk aw st r _ _ _ _ => h f hf hp d k hl hk aw st r,
      fun f hf hp d k hl hk aw st r _ _ _ _ => h f hf hp d k hl hk aw st r⟩
  rintro ⟨plane,split,other⟩
  apply reduced.1.mpr
  intro f hf hp d k hl hk aw st req bad ns
  exact classify req (plane f hf hp d k hl hk aw st req bad ns)
    (split f hf hp d k hl hk aw st req bad ns) (other f hf hp d k hl hk aw st req bad ns)

theorem childCases :
    Children ↔ AtChildren @Plane ∧ AtChildren @SplitHigh ∧ AtChildren @OtherHigh := by
  constructor
  · intro h
    exact ⟨fun f hf hp t path j job i mem a op aw st r _ _ _ =>
        h f hf hp t path j job i mem a op aw st r,
      fun f hf hp t path j job i mem a op aw st r _ _ _ _ =>
        h f hf hp t path j job i mem a op aw st r,
      fun f hf hp t path j job i mem a op aw st r _ _ _ _ =>
        h f hf hp t path j job i mem a op aw st r⟩
  rintro ⟨plane,split,other⟩
  apply reduced.2.1.mpr
  intro f hf hp t path j job i mem a op aw st req bad ns
  exact classify req (plane f hf hp t path j job i mem a op aw st req bad ns)
    (split f hf hp t path j job i mem a op aw st req bad ns)
    (other f hf hp t path j job i mem a op aw st req bad ns)

/-- The exact complement of the domain of the projected-row implication. -/
theorem outside (req : Required f a) :
    ¬ R31Centres67.Covered req ↔ 4 ≤ dimQ (ask a) ∧ ¬ Split req := by
  let r := observed req
  let := r.fld
  let := r.nf
  have lo := (actual r.input).1
  rw [R31Centres67.Covered,not_or]
  exact and_congr (by omega) Iff.rfl

theorem projected (pr : R31Centres67.Projection) (rr : AtRoots @OtherHigh)
    (rc : AtChildren @OtherHigh) (hs : solveSpec) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full := by
  obtain ⟨p,s⟩ := R31Centres67.projectionIff.mp pr
  have x : Roots := by
    apply rootCases.mpr
    refine ⟨?_,?_,rr⟩
    · intro f _ _ d k _ _ aw st req bad _ hd
      let r := observed req
      let := r.fld
      let := r.nf
      exact projective r.input (p f _ aw st req bad hd)
    intro f _ _ d k _ _ aw st req bad _ hd sp
    let r := observed req
    let := r.fld
    let := r.nf
    exact projective r.input (s f _ aw st req bad hd sp)
  have y : Children := by
    apply childCases.mpr
    refine ⟨?_,?_,rc⟩
    · intro f _ _ t _ j _ i _ a _ aw st req bad _ hd
      let r := observed req
      let := r.fld
      let := r.nf
      exact projective r.input (p f a aw st req bad hd)
    intro f _ _ t _ j _ i _ a _ aw st req bad _ hd sp
    let r := observed req
    let := r.fld
    let := r.nf
    exact projective r.input (s f a aw st req bad hd sp)
  have h := R31Shift66.application x y hs
  exact ⟨h.1.2.2.2,h⟩

theorem squareBranch (req : Required f a) (h : Sq req) :
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a) ∧ Here req :=
  sqHere req h

end Cases

/-! A dependence on any face of the five-point configuration must be the rectangle
circuit. Zero coefficients and proper subfaces are allowed at the input. -/
section Rectangle
variable {K : Type} [Field K] {a b c d : K}

def rect (a b c d : K) : RingP K :=
  C a + C b * X 0 + C c * X 1 + C d * (X 0 * X 1) + X 2

theorem distinctP :
    (0 : R31Faces66.Power) ≠ bX ∧ (0 : R31Faces66.Power) ≠ bY ∧
    (0 : R31Faces66.Power) ≠ bXY ∧ (0 : R31Faces66.Power) ≠ bT ∧
    bX ≠ bY ∧ bX ≠ bXY ∧ bX ≠ bT ∧ bY ≠ bXY ∧ bY ≠ bT ∧ bXY ≠ bT := by
  have e01 : (0 : R31Faces66.Power) ≠ bX := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : R31Faces66.Power => t 0) h : False)
  have e02 : (0 : R31Faces66.Power) ≠ bY := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : R31Faces66.Power => t 1) h : False)
  have e03 : (0 : R31Faces66.Power) ≠ bXY := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : R31Faces66.Power => t 0) h : False)
  have e04 : (0 : R31Faces66.Power) ≠ bT := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : R31Faces66.Power => t 2) h : False)
  have e12 : bX ≠ bY := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : R31Faces66.Power => t 0) h : False)
  have e13 : bX ≠ bXY := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : R31Faces66.Power => t 1) h : False)
  have e14 : bX ≠ bT := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : R31Faces66.Power => t 0) h : False)
  have e23 : bY ≠ bXY := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : R31Faces66.Power => t 0) h : False)
  have e24 : bY ≠ bT := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : R31Faces66.Power => t 1) h : False)
  have e34 : bXY ≠ bT := fun h => (by
    simpa [bXY,bX,bY,bT] using congrArg (fun t : R31Faces66.Power => t 0) h : False)
  exact ⟨e01,e02,e03,e04,e12,e13,e14,e23,e24,e34⟩

theorem rectCoeff (a b c d : K) (e : R31Faces66.Power) :
    (rect a b c d).coeff e =
      (if 0 = e then a else 0) + (if bX = e then b else 0) +
      (if bY = e then c else 0) + (if bXY = e then d else 0) + (if bT = e then 1 else 0) := by
  unfold rect
  rw [show (C a : RingP K) = monomial 0 a by rw [← C_apply]]
  simp only [cadd,MvPolynomial.coeff_C_mul,X,monomial_mul_monomial,
    MvPolynomial.coeff_monomial,bT,bXY,bX,bY,mul_one,mul_ite,mul_zero]
  rfl

theorem corners (a b c d : K) :
    (rect a b c d).coeff 0 = a ∧ (rect a b c d).coeff bX = b ∧
    (rect a b c d).coeff bY = c ∧ (rect a b c d).coeff bXY = d := by
  obtain ⟨e01,e02,e03,e04,e12,e13,e14,e23,e24,e34⟩ := distinctP
  refine ⟨?_,?_,?_,?_⟩
  · rw [rectCoeff]; simp [e01.symm,e02.symm,e03.symm,e04.symm]
  · rw [rectCoeff]; simp [e01,e12.symm,e13.symm,e14.symm]
  · rw [rectCoeff]; simp [e02,e12,e23.symm,e24.symm]
  · rw [rectCoeff]; simp [e03,e13,e23,e34.symm]

def five : Finset R31Faces66.Power := {0,bX,bY,bXY,bT}

theorem withinFive (a b c d : K) : (rect a b c d).support ⊆ five := by
  intro e he
  by_contra out
  simp only [five,Finset.mem_insert,Finset.mem_singleton,not_or] at out
  apply mem_support_iff.mp he
  rw [rectCoeff]
  simp [Ne.symm out.1,Ne.symm out.2.1,Ne.symm out.2.2.1,Ne.symm out.2.2.2.1,Ne.symm out.2.2.2.2]

theorem circuit {E : Type} [Field E] (u : R31Faces66.Power → E) (hu : Dep five u) :
    u bT = 0 ∧ u bX = -u bXY ∧ u bY = -u bXY ∧ u 0 = u bXY := by
  obtain ⟨e01,e02,e03,e04,e12,e13,e14,e23,e24,e34⟩ := distinctP
  have sum (v : R31Faces66.Power → E) :
      ∑ e ∈ five, v e = v 0 + (v bX + (v bY + (v bXY + v bT))) := by
    simp [five,e01,e02,e03,e04,e12,e13,e14,e23,e24,e34]
  have hz := hu.1
  have hx := hu.2 0
  have hy := hu.2 1
  have ht := hu.2 2
  rw [sum] at hx hy ht hz
  have tx : u bX + u bXY = 0 := by simpa [bXY,bX,bY,bT] using hx
  have ty : u bY + u bXY = 0 := by simpa [bXY,bX,bY,bT] using hy
  have tt : u bT = 0 := by simpa [bXY,bX,bY,bT] using ht
  refine ⟨tt,eq_neg_of_add_eq_zero_left tx,eq_neg_of_add_eq_zero_left ty,?_⟩
  linear_combination hz - tx - ty - tt

theorem rankOne (hs : Singular (rect a b c d)) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ a*d = b*c := by
  obtain ⟨_,_,S,ne,sub,_,_,E,field,φ,x,nz,dep⟩ := hs
  let g := rect a b c d
  let val := fun e : R31Faces66.Power => φ (g.coeff e) * e.prod (fun i n => x i ^ n)
  let u := fun e => if e ∈ S then val e else 0
  have cut : S ⊆ five := sub.trans (withinFive a b c d)
  have onS (e : R31Faces66.Power) (he : e ∈ S) : u e = val e := ite_eq_left he
  have offS (e : R31Faces66.Power) (_ : e ∈ five) (he : e ∉ S) : u e = 0 := ite_eq_right he
  have hu : Dep five u := by
    constructor
    · rw [← Finset.sum_subset cut offS]
      exact (Finset.sum_congr rfl onS).trans dep.1
    intro i
    rw [← Finset.sum_subset cut (fun e he h => by rw [offS e he h,zero_mul])]
    exact (Finset.sum_congr rfl (fun e he => congrArg (· * (e i : E)) (onS e he))).trans (dep.2 i)
  obtain ⟨ht,hx,hy,h0⟩ := circuit u hu
  have non : u bXY ≠ 0 := by
    intro h
    obtain ⟨e,he⟩ := ne
    have hn : u e ≠ 0 := by
      rw [onS e he]
      exact mul_ne_zero ((map_ne_zero_iff φ φ.injective).mpr (mem_support_iff.mp (sub he)))
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (nz i))
    apply hn
    have mem := cut he
    simp only [five,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> simp [ht,hx,hy,h0,h]
  have hot (e : R31Faces66.Power) (he : u e ≠ 0) : e ∈ S := by
    by_contra h
    exact he (ite_eq_right h)
  have m0 := hot 0 (by rw [h0]; exact non)
  have mx := hot bX (by rw [hx]; exact neg_ne_zero.mpr non)
  have my := hot bY (by rw [hy]; exact neg_ne_zero.mpr non)
  have md := hot bXY non
  obtain ⟨c0,cx,cy,cd⟩ := corners a b c d
  refine ⟨c0 ▸ mem_support_iff.mp (sub m0),cx ▸ mem_support_iff.mp (sub mx),
    cy ▸ mem_support_iff.mp (sub my),cd ▸ mem_support_iff.mp (sub md),?_⟩
  have eq : u 0 * u bXY = u bX * u bY := by rw [hx,hy,h0,neg_mul_neg]
  rw [onS _ m0,onS _ md,onS _ mx,onS _ my] at eq
  unfold val g at eq
  rw [c0,cd,cx,cy,bXY,Finsupp.prod_add_index (by simp) (by intros; rw [pow_add])] at eq
  simp [bX,bY] at eq
  apply φ.injective
  rw [map_mul,map_mul]
  apply mul_right_cancel₀ (mul_ne_zero (nz 0) (nz 1))
  linear_combination eq

/-- Converse over the ground field. All four corners of the rectangle occur,
and a weight supported on t exposes them at once. -/
theorem singularIff :
    Singular (rect a b c d) ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ a*d = b*c := by
  refine ⟨rankOne,?_⟩
  rintro ⟨ha,hb,hc,hd,det⟩
  let S : Finset R31Faces66.Power := {0,bX,bY,bXY}
  let w : ℕ → ℤ := fun i => if i = 2 then 1 else 0
  let x : ℕ → K := fun i => if i = 0 then -a / b else if i = 1 then -a / c else 1
  have sw (e) (he : e ∈ S) : wt w e = 0 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · simp [wt]
    · simp [wt,bX,w]
    · simp [wt,bY,w]
    · unfold wt bXY
      rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]
      simp [bX,bY,w]
  obtain ⟨c0,cx,cy,cd⟩ := corners a b c d
  refine ⟨w,0,S,⟨0,by simp [S]⟩,?_,?_,sw,K,inferInstance,RingHom.id K,x,?_,?_⟩
  · intro e he
    apply mem_support_iff.mpr
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · rwa [c0]
    · rwa [cx]
    · rwa [cy]
    · rwa [cd]
  · intro e he
    by_cases m : e ∈ S
    · exact ⟨(sw _ m).ge,fun _ => m⟩
    have hf := withinFive a b c d he
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at m
    have ht : e = bT := by simpa [five,m.1,m.2.1,m.2.2.1,m.2.2.2] using hf
    rw [ht]; simp [wt,bT,w]
  · intro i
    unfold x
    split_ifs
    · exact div_ne_zero (neg_ne_zero.mpr ha) hb
    · exact div_ne_zero (neg_ne_zero.mpr ha) hc
    exact one_ne_zero
  let u := fun e : R31Faces66.Power =>
    (RingHom.id K) ((rect a b c d).coeff e) * e.prod (fun i n => x i ^ n)
  have u0 : u 0 = a := by simp [u,c0]
  have ux : u bX = -a := by
    unfold u
    rw [cx]
    simpa [bX,x] using (mul_div_cancel₀ (-a) hb)
  have uy : u bY = -a := by
    unfold u
    rw [cy]
    simpa [bY,x] using (mul_div_cancel₀ (-a) hc)
  have ud : u bXY = a := by
    unfold u
    rw [cd,bXY,Finsupp.prod_add_index (by simp) (by intros; rw [pow_add])]
    have aux : d * (-a / b * (-a / c)) = a := by
      rw [div_mul_div_comm,← mul_div_assoc,div_eq_iff (mul_ne_zero hb hc),← det]
      ring
    simpa [bX,bY,x] using aux
  have sum (v : R31Faces66.Power → K) :
      ∑ e ∈ S, v e = v 0 + (v bX + (v bY + v bXY)) := by
    obtain ⟨e01,e02,e03,_,e12,e13,_,e23,_,_⟩ := distinctP
    simp [S,e01,e02,e03,e12,e13,e23]
  change Dep S u
  constructor
  · rw [sum,u0,ux,uy,ud]; ring
  intro i
  rw [sum,u0,ux,uy,ud,bXY,Finsupp.add_apply,Finsupp.zero_apply,Nat.cast_zero,Nat.cast_add]
  ring

theorem factor (hs : Singular (rect a b c d)) :
    ∃ k p y : K, k ≠ 0 ∧ p ≠ 0 ∧ y ≠ 0 ∧
      rect a b c d = C k * (C p * X 0 - 1) * (1 + C y * X 1) + X 2 := by
  obtain ⟨ha,hb,hc,_,rel⟩ := rankOne hs
  let k := -a
  let p := b/k
  let y := c/a
  have hk : k ≠ 0 := neg_ne_zero.mpr ha
  have bp : k*p = b := mul_div_cancel₀ b hk
  have cy : -(k*y) = c := by rw [show k = -a from rfl,neg_mul,neg_neg]; exact mul_div_cancel₀ _ ha
  have dy : k*p*y = d := by
    rw [bp,show y = c/a from rfl,← mul_div_assoc,← rel,mul_div_cancel_left₀ _ ha]
  refine ⟨k,p,y,hk,div_ne_zero hb hk,div_ne_zero hc ha,?_⟩
  have ar : -k = a := neg_neg _
  unfold rect
  rw [← ar,← bp,← cy,← dy]
  simp only [map_neg,map_mul]
  ring

end Rectangle

/-! Independent scaling of all three torus coordinates.
The normalized source chart and the target need only agree on the ordered readings.
The finite-kernel argument extends the two-coordinate calculation of R31Repair67. -/
section Diagonals
open R31Repair67 (entry_read entryAt paddingRad radScalar changeCover Listed listedUse spanFirst)
open R31Shift66 (scale UnitsAt Moves scale_C scale_X)
open R31General64 (spanOne)
variable {K : Type} [Field K] {σ : K →+* ℂ} {α p y z k : K}
  {q u : Request} {s t : Spec} {v : Pivot}

def diag (p y z : K) (i : ℕ) : K :=
  if i = 0 then p else if i = 1 then y else if i = 2 then z else if i = 3 then (p*y*z)⁻¹ else 1
def columnScale (p y z : K) (j : ℕ) : K :=
  if j = 1 then p else if j = 2 then y else if j = 3 then z else 1
def weights (p y z : K) (m : ℕ) (v : Pivot) (i : ℕ) : K :=
  if i < m then columnScale p y z (i%4) / columnScale p y z v.2 else 1

structure Diag (σ : K →+* ℂ) (α p y z : K) (u q : Request) (s t : Spec) [NumberField K] : Prop where
  src : InputData σ α u
  dst : InputData σ α q
  ds : dimQ u = 3
  dt : dimQ q = 3
  hp : p ≠ 0
  hy : y ≠ 0
  hz : z ≠ 0
  enc : t.1.1.map (readP α) = (s.1.1.map (readP α)).map (scale (diag p y z))
  cs : Closure α u s
  ct : Closure α q t

theorem torusUnits (hp : p ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) : UnitsAt (diag p y z) := by
  intro i;unfold diag;split_ifs <;> simp [hp,hy,hz]

theorem columnScaleNe (hp : p ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (j : ℕ) : columnScale p y z j ≠ 0 := by
  unfold columnScale;split_ifs <;> simp [hp,hy,hz]

theorem weightsUnits (hp : p ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (m : ℕ) (v : Pivot) :
    UnitsAt (weights p y z m v) := by
  intro i;unfold weights;split
  · exact div_ne_zero (columnScaleNe hp hy hz _) (columnScaleNe hp hy hz _)
  exact one_ne_zero

section Pairing
variable [NumberField K] (a : Diag σ α p y z u q s t)
include a

theorem Diag.len : s.1.1.length = t.1.1.length := by
  simpa using (congrArg List.length a.enc).symm
theorem Diag.width : widthQ u s = widthQ q t := by rw [widthQ,widthQ,a.ds,a.dt,a.len]
theorem Diag.piv : pivots u s = pivots q t := by rw [pivots,pivots,a.ds,a.dt,a.len]

theorem Diag.torus : Moves (diag p y z) (ideal α [torusEq u]) (ideal α [torusEq q]) := by
  apply R31Shift66.Trans.moves (torusUnits a.hp a.hy a.hz)
  simp only [R31Shift66.Trans,List.map_cons,List.map_nil,List.cons.injEq,and_true,
    torus_read a.dst.isolated,torus_read a.src.isolated,a.dt,a.ds]
  have h : C (p*y*z) * C ((p*y*z)⁻¹) = (1 : RingP K) := by
    rw [← map_mul,mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero a.hp a.hy) a.hz),map_one]
  simp only [mul_inv_rev,map_mul] at h
  norm_num [productX,show List.range 3 = [0,1,2] from rfl,diag]
  linear_combination -(X 0 * X 1 * X 2 * X 3) * h

theorem Diag.embed {i : ℕ} (hi : i < widthQ q t) :
    scale (diag p y z) (readP α (getP (embedP u s) i)) =
      C (columnScale p y z (i%4)) * readP α (getP (embedP q t) i) := by
  have hs : i < widthQ u s := by rwa [a.width]
  rw [entry_read a.src.isolated hs,entry_read a.dst.isolated hi,a.enc,a.ds,a.dt]
  have hcol (j) (h : j < 4) : scale (diag p y z) (coordP K j) = C (columnScale p y z j) * coordP K j := by
    interval_cases j <;> norm_num [coordP,columnScale,diag]
  have ha : i/4 < (s.1.1.map (readP α)).length := by
    rw [List.length_map,Nat.div_lt_iff_lt_mul (by decide : 0 < 4)]
    rw [widthQ,a.ds] at hs;exact hs
  rw [List.length_map] at ha
  simp only [entryAt,show 3+1 = (4 : ℕ) by rfl,List.getElem?_map,map_mul,
    hcol _ (Nat.mod_lt _ (by decide : 0 < 4))]
  rw [List.getElem?_eq_getElem ha];simp only [Option.map_some,Option.getD_some];ring

theorem Diag.kernel (hv : v ∈ pivots q t) :
    Moves (weights p y z (widthQ q t) v) (ideal α (baseI u s v)) (ideal α (baseI q t v)) := by
  have vs : v ∈ pivots u s := by rwa [a.piv]
  obtain ⟨F,k,τ,ht⟩ := torus_field a.dst.isolated
  let τ' := τ.comp (scale (diag p y z))
  have ht' : RingHom.ker τ' = ideal α [torusEq u] := by
    ext x
    rw [a.torus x,← ht];simp only [RingHom.mem_ker,τ',RingHom.comp_apply]
  let n := widthQ q t
  let j := slot q v
  let w := weights p y z n v
  have hj : j < n := by simpa only [embed_len] using at_slot hv
  have jm : j%4 = v.2 := by
    have h := (pivot_bound hv).2
    rw [a.dt] at h
    unfold j slot;rw [a.dt];omega
  have js : slot u v = j := by unfold j;rw [slot,slot,a.dt,a.ds]
  have val (i : ℕ) (h : i < n) :
      U τ' α u s i = τ (C (columnScale p y z (i%4))) * U τ α q t i := by
    unfold U atT τ'
    rw [RingHom.comp_apply,a.embed h,map_mul]
  have nz : τ (C (columnScale p y z v.2)) ≠ 0 :=
    (map_ne_zero_iff (τ.comp C) (τ.comp C).injective).mpr (columnScaleNe a.hp a.hy a.hz _)
  by_cases hz : U τ α q t j = 0
  · have h₀ := (empty_pivot a.dst.isolated ht a.ct hv hz).1
    have h₁ := (empty_pivot a.src.isolated ht' a.cs vs (by rw [js,val j hj,hz,mul_zero])).1
    rw [(Ideal.eq_top_iff_one _).mpr h₀,(Ideal.eq_top_iff_one _).mpr h₁]
    intro x;simp
  let r := eval₂Hom (τ.comp C) (fun i => U τ α q t i / U τ α q t j)
  have rc (b : K) : r (C b) = τ (C b) := by simp [r]
  have rx (i : ℕ) (_ : i < n) : r (X i) * U τ α q t j = U τ α q t i := by
    simp [r,div_mul_cancel₀ _ hz]
  have kt := saturated a.dst ht a.ct hv hz rc rx
  let b := r.comp (scale w)
  have bc (z : K) : b (C z) = τ' (C z) := by simp [b,τ',rc]
  have bx (i : ℕ) (h : i < widthQ u s) :
      b (X i) * U τ' α u s (slot u v) = U τ' α u s i := by
    rw [a.width] at h
    rw [js,val j hj,val i h,jm]
    change i < n at h
    simp only [b,RingHom.comp_apply,scale_X,map_mul,rc,w,weights,ite_eq_left h]
    have e : τ (C (columnScale p y z (i%4) / columnScale p y z v.2)) * τ (C (columnScale p y z v.2)) =
        τ (C (columnScale p y z (i%4))) := by
      rw [← map_mul,← map_mul,div_mul_cancel₀ _ (columnScaleNe a.hp a.hy a.hz _)]
    rw [mul_mul_mul_comm,e,rx i h]
  have ks := saturated a.src ht' a.cs vs
    (by rw [js,val j hj,jm];exact mul_ne_zero nz hz) bc bx
  have fs := base_fits a.cs vs
  rw [a.width] at fs ks
  exact R31Shift66.fittedKernel (n := n) (weightsUnits a.hp a.hy a.hz _ v) fs (base_fits a.ct hv) ks kt

theorem Diag.normalized (hv : v ∈ pivots q t) {j : ℕ} (hj : j < 4) :
    weights p y z (widthQ q t) v (v.1*4+j) = columnScale p y z j * (columnScale p y z v.2)⁻¹ := by
  have h := slot_lt (pivot_bound hv).1 (show j < dimQ q+1 by rw [a.dt];exact hj)
  rw [slot,a.dt] at h
  rw [weights,ite_eq_left h,show (v.1*4+j)%4 = j by omega,div_eq_mul_inv]


end Pairing

def contact (k p y : K) (v : Pivot) : RingP K :=
  let Z := fun j => (X (v.1*4+j) : RingP K)
  Z 0 * Z 1 * Z 2 * Z 3 *
    (Z 0 * Z 3 + C k * (C p * Z 1 - Z 0) * (Z 0 + C y * Z 2))

theorem paddedTarget (hi : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (hk : k ≠ 0) (hp : p ≠ 0) (hy : y ≠ 0)
    (hg : readP α (graphP q) = C k * (C p * X 0 - 1) * (1 + C y * X 1) + X 2)
    (v : Pivot) :
    readP α (boundary q v) = (X (v.1*4))^(degreeP (graphP q)-2) * contact k p y v := by
  let W : Words → RingP K := fun w => (w.map X).prod
  have h : readP α (graphP q) =
      C (k*p) * W [0] + C (-k) * W [] + C (k*p*y) * W [0,1] +
      C (-(k*y)) * W [1] + C 1 * W [2] := by
    rw [hg]; simp [W]; ring
  have hxy : bXY ∈ (readP α (graphP q)).support := by
    have hr : readP α (graphP q) = rect (-k) (k*p) (-(k*y)) (k*p*y) := by
      rw [hg]; simp [rect]; ring
    rw [hr,mem_support_iff,(corners _ _ _ _).2.2.2]
    exact mul_ne_zero (mul_ne_zero hk hp) hy
  have h2 := (le_totalDegree hxy).trans (true_degree α (graphP q))
  change Finsupp.degree bXY ≤ degreeP (graphP q) at h2
  rw [show bXY = expo [0,1] by simp [bXY,bX,bY,expo],expo_len] at h2
  change 2 ≤ degreeP (graphP q) at h2
  obtain ⟨n,en⟩ := Nat.exists_eq_add_of_le h2
  rw [boundary,read_mul hi,divisorP,read_prod hi,graphHom,padded,h,
    hom_add,hom_add,hom_add,hom_add]
  unfold W
  rw [hom_word,hom_word,hom_word,hom_word,hom_word]
  rw [en,Nat.add_comm 2 n]
  simp [y0,tailY,hd,show List.range 3 = [0,1,2] from rfl,read_atom,liftIndex,slot,
    contact,pow_add]
  ring

theorem Diag.boundaryRad [NumberField K] (a : Diag σ α p y z u q s t)
    (deg : degreeP (graphP u) = 4)
    (gs : readP α (graphP u) = C (z*k) * (X 0 - 1) * (1 + X 1) + X 2)
    (hk : k ≠ 0)
    (gt : readP α (graphP q) = C k * (C p * X 0 - 1) * (1 + C y * X 1) + X 2)
    (hv : v ∈ pivots q t) :
    (Ideal.span {scale (weights p y z (widthQ q t) v) (readP α (boundary u v))}).radical =
      (Ideal.span {readP α (boundary q v)}).radical := by
  let scalar := p*y*z^2*(columnScale p y z v.2)⁻¹^8
  have hn : scalar ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero a.hp a.hy) (pow_ne_zero _ a.hz))
    (pow_ne_zero _ (inv_ne_zero (columnScaleNe a.hp a.hy a.hz _)))
  have hg : readP α (graphP u) = C (z*k) * (X 0 - C (1:K)) * (1 + X 1) + X 2 := by
    rw [map_one]; exact gs
  have hs : scale (weights p y z (widthQ q t) v) (readP α (boundary u v)) =
      C scalar * ((X (v.1*4))^2 * contact k p y v) := by
    rw [R31Shift66.contact a.src.isolated a.ds deg hg]
    simp only [map_mul,map_pow,map_add,map_sub,map_one,scale_C,scale_X,
      a.normalized hv (j := 0) (by decide),a.normalized hv (j := 1) (by decide),
      a.normalized hv (j := 2) (by decide),a.normalized hv (j := 3) (by decide)]
    unfold scalar
    simp only [map_mul,map_pow]
    norm_num [columnScale,contact]
    ring
  have div : (X (v.1*4) : RingP K) ∣ contact k p y v := by
    simp only [contact,Nat.add_zero]
    exact (((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans
      (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  rw [hs,radScalar hn,paddedTarget a.dst.isolated a.dt hk a.hp a.hy gt,
    paddingRad div,paddingRad div]

theorem translatedList [NumberField K] {a : State} (hi : InputData σ α (ask a))
    (dt : dimQ (ask a) = 3) (hk : k ≠ 0) (hp : p ≠ 0) (hy : y ≠ 0)
    (gt : readP α (graphP (ask a)) = C k * (C p * X 0 - 1) * (1 + C y * X 1) + X 2) :
    let z := (Moving.P : K) / k
    Listed α (ask a) (aux12 (C p * X 0) (C y * X 1) (C z * X 2)) := by
  intro z
  have hc : (Moving.P : K) ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
  have hz : z ≠ 0 := div_ne_zero hc hk
  obtain ⟨u,src,ds,deg,gs,js⟩ := R31Shift66.normalized hi dt Moving.P
  obtain ⟨s,base,all⟩ := R31Shift66.normalizedMenu src ds deg hc gs js
  have gs' : readP α (graphP u) = C (z*k) * (X 0 - 1) * (1 + X 1) + X 2 := by
    rw [show z*k = (Moving.P : K) from div_mul_cancel₀ _ hk]; exact gs
  let q := ask a
  let H := aux12 (C p * X 0 : Small K (dimQ q+1))
    (C y * X ⟨min 1 (dimQ q),by omega⟩) (C z * X ⟨min 2 (dimQ q),by omega⟩)
  let V := aux12 (C p * X 0 : RingP K) (C y * X 1) (C z * X 2)
  have ew : H.map inc = V := by simp [H,V,inc,aux12,q,dt]
  have eq : V = (aux12 (X 0) (X 1) (X 2)).map (scale (diag p y z)) := by
    norm_num [V,aux12,diag]
  have sp : spanOne α q H := by
    apply spanFirst hi.isolated dt H (by change 0 < 12; decide) (C z⁻¹ * X 0 * X 1 * X 3)
    have h : C z⁻¹ * C z = (1:RingP K) := by rw [← map_mul,inv_mul_cancel₀ hz,map_one]
    simp [productX,show List.range 3 = [0,1,2] from rfl,H,aux12,inc,q,dt]
    linear_combination -(X 0*X 1*X 2*X 3) * h
  refine ⟨H,by simp [H,aux12],sp,ew,?_⟩
  intro t et ct v hv
  have enc : t.1.1.map (readP α) = (s.1.1.map (readP α)).map (scale (diag p y z)) := by
    rw [base.ha,et]; exact eq
  have d : Diag σ α p y z u q s t := ⟨src,hi,ds,dt,hp,hy,hz,enc,base.cl,ct⟩
  have vs : v ∈ pivots u s := by rwa [d.piv]
  apply changeCover src hi base.cl ct vs hv (ds.trans dt.symm) d.width
    (weightsUnits hp hy hz _ v) (d.kernel hv) (d.boundaryRad deg gs' hk gt hv)
  intro J hJ sub
  obtain ⟨l,hl,hn⟩ := all v vs J hJ sub
  exact ⟨l,hl.1.1,hn⟩

theorem translate {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {α : K} {a : State}
    (k p y : K) (hi : InputData σ α (ask a)) (hd : dimQ (ask a) = 3)
    (hk : k ≠ 0) (hp : p ≠ 0) (hy : y ≠ 0)
    (hg : readP α (graphP (ask a)) = C k * (C p * X 0 - 1) * (1 + C y * X 1) + X 2) :
    ProjectiveData α (ask a) ∧ LocalProblem α (ask a) :=
  listedUse hi (translatedList hi hd hk hp hy hg)
end Diagonals

section Guard
variable {f : Solver} {a : State}

theorem boxUse (req : Required f a) (bad : Bad req) (h : InBox req) :
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a) ∧ Here req := by
  let r := observed req
  let := r.fld
  let := r.nf
  obtain ⟨hd,A,B,C',D,g⟩ := h
  change readP r.α (graphP (ask a)) = rect A B C' D at g
  change Singular (readP r.α (graphP (ask a))) at bad
  rw [g] at bad
  obtain ⟨k,p,y,hk,hp,hy,e⟩ := factor bad
  exact translate k p y r.input hd hk hp hy (g.trans e)

/-- No solver, stuckness or Away condition is needed at the mathematical interface. -/
theorem regularHere (req : Required f a) (good : ¬ Bad req) : Here req := by
  let r := observed req
  let := r.fld
  let := r.nf
  obtain ⟨_,_,W,hw,data,_,_⟩ := R31Fan67.realized f a req
  exact siteStep r.input ⟨W,hw,R31Newton67.charts r.input good W hw
    (R31NewtonJoin68.transfer r.α (ask a) W data)⟩

theorem boxHere (req : Required f a) (h : InBox req) : Here req := by
  by_cases b : Bad req
  · exact (boxUse req b h).2
  exact regularHere req b

theorem boxUnstuck (hr : Partrec f) (hp : Positive f) (req : Required f a) (h : InBox req) :
    ∃ j, j ∈ execute f (serve service) discriminant a :=
  (execution_iff hr hp req).mpr (boxHere req h)

theorem sqBox (req : Required f a) (h : Sq req) : InBox req := by
  let r := observed req
  let := r.fld
  obtain ⟨hd,p,_,e⟩ := h
  refine ⟨hd,-1,p,-1,p,?_⟩
  rw [e]
  simp [R31Repair67.square]
  ring

theorem forced (hr : Partrec f) (hp : Positive f)
    (st : ¬ ∃ j, j ∈ execute f (serve service) discriminant a) (req : Required f a) :
    Bad req ∧ ¬ InBox req ∧ ¬ Sq req := by
  have n : ¬ InBox req := fun h => st (boxUnstuck hr hp req h)
  refine ⟨?_,n,fun h => n (sqBox req h)⟩
  by_contra g
  exact st ((execution_iff hr hp req).mpr (regularHere req g))

theorem sharper :
    (Roots ↔ AtRoots @Beyond) ∧ (Children ↔ AtChildren @Beyond) := by
  constructor
  · constructor
    · exact fun h f hf hp d k hl hk aw st r _ _ _ => h f hf hp d k hl hk aw st r
    intro h
    apply reduced.1.mpr
    intro f hf hp d k hl hk aw st req b ns
    exact h f hf hp d k hl hk aw st req b ns (forced hf hp st req).2.1
  constructor
  · exact fun h f hf hp t path j job i mem a op aw st r _ _ _ =>
      h f hf hp t path j job i mem a op aw st r
  intro h
  apply reduced.2.1.mpr
  intro f hf hp t path j job i mem a op aw st req b ns
  exact h f hf hp t path j job i mem a op aw st req b ns (forced hf hp st req).2.1

theorem sharp (rr : AtRoots @Beyond) (rc : AtChildren @Beyond) (hs : solveSpec) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  let h := R31Shift66.application (sharper.1.mpr rr) (sharper.2.mpr rc) hs
  ⟨h.1.2.2.2,h⟩

def NeedImage (req : Required f a) : Prop := ¬ InBox req → AtImage req

theorem smallerImages (rr : AtRoots @NeedImage) (rc : AtChildren @NeedImage)
    (hs : solveSpec) : SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full := by
  apply imageUse _ _ hs
  · intro f hf hp d k hl hk aw st req b ns
    exact rr f hf hp d k hl hk aw st req b ns (forced hf hp st req).2.1
  intro f hf hp t path j job i mem a op aw st req b ns
  exact rc f hf hp t path j job i mem a op aw st req b ns (forced hf hp st req).2.1

end Guard

/-! A live, Away, singular observation beyond Sq. Its constant coefficient
is -2, unlike offGrid (-1) or any positive grid shift (-P*M). -/
section Controls
variable {K : Type} [Field K] {σ : K →+* ℂ} {α : K}

def shiftTwo : Polynomial ℂ := Polynomial.C (Moving.P : ℂ) * Polynomial.X - Polynomial.C 2

theorem neighborClass (L : ℕ) (hL : 0 < L) :
    IsClassForm (Moving.seq 1 2) L 0 (Example.bases L)
      (fun _ => Polynomial.C (L : ℂ) * Polynomial.X - Polynomial.C 2) := by
  obtain ⟨h1,h2,_⟩ := Moving.form L 0 hL
  refine ⟨h1,h2,?_,?_⟩
  · intro i he
    have hx := congrArg (fun p : Polynomial ℂ => p.coeff 0) he
    norm_num at hx
  intro m
  rw [Nat.add_zero,Moving.seq,Int.cast_mul,Example.trace,expPolySum,Fin.sum_univ_two,pow_mul,pow_mul]
  simp [Example.bases,mul_add]

theorem neighborForm : Presented neighbor (Example.bases Moving.P) (fun _ => shiftTwo) := by
  obtain ⟨H,h⟩ := Moving.recurrent 1 2
  exact ⟨4,H,Moving.coeffs,Moving.seq 1 2,0,h,Moving.pos,rfl,neighborClass Moving.P Moving.pos,by decide⟩

theorem neighborRead [NumberField K] (k : ℕ)
    (hi : InputData σ α (ask (seedState neighbor k))) :
    let q := ask (seedState neighbor k)
    dimQ q = 3 ∧ readP α (graphP q) = rect (-2) (Moving.P : K) (-2) (Moving.P : K) := by
  have he : MvPolynomial.map σ (C (Moving.P : K) * X 0 - C 2) =
      Polynomial.eval₂RingHom C (X 0) shiftTwo := by
    rw [shiftTwo,map_sub,map_sub,map_mul,map_mul,map_X,map_C,map_C,map_natCast,map_ofNat]
    change _ = Polynomial.eval₂ C (X 0) (Polynomial.C (Moving.P : ℂ)) *
      Polynomial.eval₂ C (X 0) Polynomial.X - Polynomial.eval₂ C (X 0) (Polynomial.C 2)
    rw [Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_C]
  obtain ⟨hd,hg,_⟩ := descend neighborForm k hi _ he
  refine ⟨hd,?_⟩
  rw [hg]
  simp only [rect,map_neg]
  ring

theorem neighborTest :
    live neighbor = true ∧ ∀ (f : Solver) (k : ℕ), k < period56 neighbor →
      Required f (seedState neighbor k) ∧ Away (seedState neighbor k) ∧
      ∀ req : Required f (seedState neighbor k),
        Bad req ∧ ¬ Sq req ∧ InBox req ∧ Here req := by
  refine ⟨pair_live neighborForm (Example.shape _) rfl,?_⟩
  intro f k hk
  have h := requiredPair neighborForm f k hk
  refine ⟨h,?_,?_⟩
  · let r := observed h
    let := r.fld
    let := r.nf
    apply different r.input
    intro M hm
    rw [(neighborRead k r.input).2]
    simp only [rect,map_add,map_mul,map_neg,eval_X,eval_C,mul_zero,add_zero,neg_mul,neg_zero,ne_eq,neg_inj]
    intro e
    have eq : (2:ℕ) = Moving.P * M := Nat.cast_injective (R := r.K)
      (by rw [Nat.cast_ofNat,Nat.cast_mul,e])
    have bound : 6 ≤ Moving.P :=
      show Nat.factorial 3 ≤ (torsionBound (Nat.factorial 4)).factorial from
        Nat.factorial_le (by decide)
    have le := Nat.mul_le_mul bound hm
    rw [← eq] at le
    exact (by decide : ¬ 6 * 1 ≤ 2) le
  intro req
  let r := observed req
  let := r.fld
  let := r.nf
  obtain ⟨hd,hg⟩ := neighborRead k r.input
  have box : InBox req := ⟨hd,-2,(Moving.P : r.K),-2,(Moving.P : r.K),hg⟩
  refine ⟨?_,?_,box,boxHere req box⟩
  · change Singular (readP r.α (graphP (ask (seedState neighbor k))))
    rw [hg,singularIff]
    have hp : (Moving.P : r.K) ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
    exact ⟨by norm_num,hp,by norm_num,hp,mul_comm _ _⟩
  rintro ⟨_,p,_,e⟩
  have eq := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:r.K))) (hg.symm.trans e)
  simp only [R31Repair67.square,rect,map_add,map_sub,map_mul,map_neg,map_one,eval_X,eval_C,
    mul_zero,add_zero,zero_sub,mul_one,neg_inj] at eq
  norm_num at eq

theorem offGridTest :
    live offGrid = true ∧ ∀ (f : Solver) (k : ℕ), k < period56 offGrid →
      Required f (seedState offGrid k) ∧ Away (seedState offGrid k) ∧
      ∀ req : Required f (seedState offGrid k),
        Bad req ∧ Sq req ∧ InBox req ∧ Here req := by
  refine ⟨observeOffGrid.1,?_⟩
  intro f k hk
  obtain ⟨h,aw,all⟩ := observeOffGrid.2 f k hk
  refine ⟨h,aw,?_⟩
  intro req
  let r := observed req
  let := r.fld
  let := r.nf
  obtain ⟨hd,hg,bad⟩ := all req
  have sq : Sq req := ⟨hd,(Moving.P : r.K),Nat.cast_ne_zero.mpr Moving.pos.ne',hg⟩
  exact ⟨bad,sq,sqBox req sq,(squareBranch req sq).2⟩

theorem rankMiss : ¬ Singular (rect (1 : ℚ) 1 1 2) := by
  rw [singularIff]
  norm_num

end Controls
end R31Apply68
end
