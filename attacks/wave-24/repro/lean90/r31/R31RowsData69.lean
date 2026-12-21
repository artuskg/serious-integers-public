import R31Plane68
import R31Image68
import R31NewtonJoin68
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Rows69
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

/- Coordinates h,X,Y,S,T. All four sections have the same frame. -/
abbrev Axis := Fin 5
abbrev Col := Fin 4
abbrev Vect := Col → ℕ
abbrev Table := Axis → Vect
abbrev Tag := Axis × Vect
def up (c : Bool) (h x : R) := if c then x^2+h^2 else x-h
def coeffU (c : Bool) (d : ℕ) (h s : R) := if c then s*h^d else s*h^(d+1)
def sections (c : Bool) (d : ℕ) (h x y s t : R) : List R :=
  [t*h^2,coeffU c d h s * up c h x,s*h^(d+1)*(y-h),t*x*y]
def pointIdeal (c : Bool) (h x y t : R) := Ideal.span ({t,up c h x,y-h} : Set R)
def fourth (c : Bool) (d : ℕ) (h x s : R) :=
  if c then s*h^d*x^2 else s*h^(d+1)
def residualIdeal (c : Bool) (d : ℕ) (h x y s t : R) :=
  Ideal.span ({t*h^2,t*x*y,s*h^(d+1),fourth c d h x s} : Set R)
def rowIdeal (c : Bool) (d : ℕ) (h x y s t : R) :=
  Ideal.span {u | u ∈ sections c d h x y s t}
def PatchOK (c : Bool) (h x y s t : R) :=
  (IsUnit h ∨ (IsUnit x ∧ IsUnit (up c h x)) ∨ IsUnit (y-h)) ∧
  (IsUnit s ∨ IsUnit t)
def Factor (c : Bool) (d : ℕ) : Prop :=
  ∀ {A : Type} [CommRing A] (h x y s t : A), PatchOK c h x y s t →
    rowIdeal c d h x y s t = pointIdeal c h x y t * residualIdeal c d h x y s t

def FrameLaw (K : Type) [Field K] (q : Request) (c : Bool) : Prop :=
  ∀ {A : Type} [CommRing A] (φ : RingP K →+* A) (h s : A),
    let d := degreeP (graphP q)
    let x := φ (X 0)
    let y := φ (X 1)
    let t := φ (X 2)
    sections c d h (h*x) (h*y) s (s*h^d*t) =
      ((pointRows K q c).map inc).map (fun p => s*h^(d+2) * φ p) ∧
    (IsUnit h → IsUnit s →
      rowIdeal c d h (h*x) (h*y) s (s*h^d*t) = Ideal.span ({t,centreU c x,y-1} : Set A))

/- Column order Th²,TXY,Sh^(d+1),Sh^d X². In the linear case the last
   repeats the third, so both inputs use one type of order vector. -/
def initialTable (c : Bool) (d : ℕ) : Table :=
  ![![2,0,d+1,if c then d else d+1], ![0,1,0,if c then 2 else 0],
    ![0,1,0,0], ![0,0,1,1], ![1,1,0,0]]
def mono (A : Table) (z : Axis → R) (k : Col) := ∏ i, z i ^ (A i k)
def diff (p : Col × Col) (u : Tag) := (u.2 p.1 : ℤ) - u.2 p.2
def tag (A : Table) (i : Axis) : Tag := (i,A i)
def conflicts (p : Col × Col) (A : Table) : Finset (Edge Tag) :=
  let U := Finset.univ.image (tag A)
  (U ×ˢ U).filter fun e => 0 < diff p e.1 ∧ diff p e.2 < 0
def fork (A : Table) (i j : Axis) : Table := Function.update A i (A i + A j)
def pull (i j : Axis) (z : Axis → R) : Axis → R := Function.update z j (z i * z j)
def Oriented (A : Table) (p : Col × Col) := ∀ i, A i p.1 ≤ A i p.2
def Linearized (A : Table) : Prop := ∀ p, Oriented A p ∨ Oriented A p.swap
abbrev Substitution69 := ∀ {A : Type} [CommRing A], (Axis → A) → (Axis → A)
def compose (b : Substitution69) (i j : Axis) : Substitution69 := fun z => b (pull i j z)
def Root : Substitution69 := fun z => z
def Leaf (c : Bool) (d : ℕ) (A : Table) (b : Substitution69) : Prop :=
  Linearized A ∧ ∃ k : Col, (∀ l i, A i k ≤ A i l) ∧
    ∀ {B : Type} [CommRing B] (z : Axis → B),
      let v := b z
      (∀ l, mono (initialTable c d) v l = mono A z l) ∧
      residualIdeal c d (v 0) (v 1) (v 2) (v 3) (v 4) = Ideal.span {mono A z k} ∧
      (PatchOK c (v 0) (v 1) (v 2) (v 3) (v 4) →
        ∀ e : B, pointIdeal c (v 0) (v 1) (v 2) (v 4) = Ideal.span {e} →
        rowIdeal c d (v 0) (v 1) (v 2) (v 3) (v 4) = Ideal.span {e * mono A z k})
/-- Both charts are required at every blowup, regardless of the sign of the sum. -/
inductive Resolution (c : Bool) (d : ℕ) : Table → Substitution69 → Prop
  | finish {A b} : Leaf c d A b → Resolution c d A b
  | split {A b} (p : Col × Col) (i j : Axis)
      (present : (tag A i,tag A j) ∈ conflicts p A)
      (largest : ∀ e ∈ conflicts p A, gap (diff p) e ≤ gap (diff p) (tag A i,tag A j))
      (left : Star (diff p) (conflicts p A) (conflicts p (fork A i j)) (tag A i,tag A j))
      (right : Star (diff p) (conflicts p A) (conflicts p (fork A j i)) (tag A i,tag A j)) :
      Resolution c d (fork A i j) (compose b i j) →
      Resolution c d (fork A j i) (compose b j i) → Resolution c d A b

def Prepared (α : K) (q : Request) (c : Bool) : Prop :=
  let d := degreeP (graphP q)
  (if c then 6 else 3) ≤ d ∧ FrameLaw K q c ∧ Factor c d ∧
    Resolution c d (initialTable c d) Root ∧
    Move (before c) (after c) ∧ PowerRow q (pointRows K q c) ∧
    NoBase α q (pointRows K q c) ∧ Extend q [1] (pointRows K q c)

def OrderedCharts (α : K) (q : Request) (W : Rows K q) : Prop :=
  let H := W.map (Ideal.Quotient.mk (rel α q))
  ∀ v : Pivot, v.1 < W.length → v.2 < dimQ q+1 →
    sectionAt H (slot q v) ≠ 0 →
    let m := W.length * (dimQ q+1)
    ∃ I : Ideal (Small K m),
      Restricts ((Ideal.Quotient.mk (rel α q)).comp C) (sectionAt H)
        (sectionAt H (slot q v)) I ∧
      ReducedChart I (dimQ q) (trim K m (readP α (boundary q v)))
def FinishWith (α : K) (q : Request) (W : Rows K q) : Prop :=
  ∃ G : Rows K q, PowerRow q G ∧ OrderedCharts α q (tensorRows q W G)
def Missing (α : K) (q : Request) : Prop :=
  (∀ c, readP α (graphP q) = cuspPoly K c → Prepared α q c →
    FinishWith α q (pointRows K q c)) ∧
  ((∀ c, readP α (graphP q) ≠ cuspPoly K c) →
    ∃ W : Rows K q, PowerRow q W ∧ OrderedCharts α q W)
def Need : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 → ¬ Sq req → ¬ SmallBox req →
    let o := observed req
    letI := o.fld
    Actual o.α (ask a) → readP o.α (ask a).2.2.2.1.1 ≠ 0 → Missing o.α (ask a)
end R31Rows69
end
