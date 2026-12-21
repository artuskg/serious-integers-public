import R31Faces66
import R31Shift66
import R31ShiftFreeze66

/- The polynomial and finite conormal interfaces. No observations are replaced. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Repair67
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31General64 (spanOne)
open R31Faces66 (Bad LocalData ProjectiveData offGrid)
open R31Shift66 (scale UnitsAt Moves)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
variable {K F : Type} [Field K] [Field F] {α p c : K} {σ : K →+* ℂ}
  {q u : Request} {s t : Spec} {v : Pivot} {f : Solver} {a : State} {m d : ℕ}

def square (p : K) : RingP K := (C p * X 0 - 1) * (1 + X 1) + X 2
def torDiag (p c : K) (i : ℕ) : K :=
  if i = 0 then p else if i = 2 then c else if i = 3 then (p*c)⁻¹ else 1
def col (p c : K) (j : ℕ) : K := if j = 1 then p else if j = 3 then c else 1
def pivotDiag (p c : K) (m : ℕ) (v : Pivot) (i : ℕ) : K :=
  if i < m then col p c (i%4) / col p c v.2 else 1

def B₂ {A : Type} [CommRing A] (p h x y t : A) :=
  h*x*y*t*(h*t+(p*x-h)*(h+y))
def contact2 (p : K) (v : Pivot) :=
  let Z := fun j => (X (v.1*4+j) : RingP K)
  B₂ (C p) (Z 0) (Z 1) (Z 2) (Z 3)

def three (p c : K) : List (RingP K) :=
  let x := C p * X 0
  let b := x - 1
  let z := C c * X 2
  [x*z,b*x*(X 1-1),2*z+2*b^2*(X 1-1)+3*b*(b-1)]

def OneCover (α : K) (q : Request) (W : List (RingP K)) : Prop :=
  ∃ s : Spec, s.1.1.map (readP α) = W ∧ Closure α q s ∧
    ∀ v ∈ pivots q s, Avoid α (baseI q s v) (Frame α q s v)

def Listed (α : K) (q : Request) (W : List (RingP K)) : Prop :=
  ∃ H : List (Small K (dimQ q+1)), H ≠ [] ∧ spanOne α q H ∧ H.map inc = W ∧
    ∀ s : Spec, s.1.1.map (readP α) = W → Closure α q s →
    ∀ v ∈ pivots q s,
      LocalData (ideal α (baseI q s v)) (widthQ q s) (dimQ q) (readP α (boundary q v)) ∧
      Avoid α (baseI q s v) (Frame α q s v)

def Geom (α : K) (q : Request) (s : Spec) (v : Pivot) : Prop :=
  LocalData (ideal α (baseI q s v)) (widthQ q s) (dimQ q) (readP α (boundary q v))

/-- Source and destination can have entirely different encodings. -/
structure Pair (σ : K →+* ℂ) (α p c : K) (u q : Request) (s t : Spec) [NumberField K] : Prop where
  src : InputData σ α u
  dst : InputData σ α q
  ds : dimQ u = 3
  dt : dimQ q = 3
  deg : degreeP (graphP u) = 4
  gs : readP α (graphP u) = C c * (X 0 - 1) * (1 + X 1) + X 2
  gt : readP α (graphP q) = square p
  hp : p ≠ 0
  hc : c ≠ 0
  enc : t.1.1.map (readP α) = (s.1.1.map (readP α)).map (scale (torDiag p c))
  cs : Closure α u s
  ct : Closure α q t

def Transport : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {α p c : K} {u q : Request}
    {s t : Spec}, Pair σ α p c u q s t →
    Moves (torDiag p c) (ideal α [torusEq u]) (ideal α [torusEq q]) ∧
    Moves (torDiag p c)⁻¹ (ideal α [torusEq q]) (ideal α [torusEq u]) ∧
    pivots u s = pivots q t ∧ widthQ u s = widthQ q t ∧
    ∀ v ∈ pivots q t,
      let w := pivotDiag p c (widthQ q t) v
      let h := (X (v.1*4) : RingP K)
      let S := scale w (readP α (boundary u v))
      let B := readP α (boundary q v)
      UnitsAt w ∧ w (slot q v) = 1 ∧ (∀ i ≥ widthQ q t, w i = 1) ∧
      Moves w (ideal α (baseI u s v)) (ideal α (baseI q t v)) ∧
      Moves w⁻¹ (ideal α (baseI q t v)) (ideal α (baseI u s v)) ∧
      S = C (p*c^2*(col p c v.2)⁻¹^8)*h^2*contact2 p v ∧
      2 ≤ degreeP (graphP q) ∧ B = h^(degreeP (graphP q)-2)*contact2 p v ∧
      (Ideal.span {S}).radical = (Ideal.span {B}).radical ∧
      (Geom α u s v ↔ Geom α q t v) ∧
      (Avoid α (baseI u s v) (Frame α u s v) ↔ Avoid α (baseI q t v) (Frame α q t v))

def SmallInc (K : Type) [Field K] (m : ℕ) : Small K m →+* RingP K :=
  (rename (Fin.val : Fin m → ℕ)).toRingHom
def grad (j : Fin m) (p : RingP K) : RingP K :=
  (aeval (R31Model59.tangent (fun i => X i)
    (fun i => if i = j.val then 1 else 0)) p).snd
def stack (m : ℕ) (P : List (RingP K)) : Matrix (Fin m) (Fin m) (RingP K) :=
  Matrix.of fun i j => grad j (P[i.val]?.getD 0)

/-- A condition on the conormal fiber and passing divisors at a single closed point.
No denominator valid elsewhere, generator equality on an open or encoding. -/
def CrossingFibers (I : Ideal (Small K m)) (d : ℕ) (b : Small K m) : Prop :=
  ∀ M : Ideal (Small K m), M.IsMaximal → I ≤ M →
    ∃ R L T : List (Small K m),
      R.length + d = m ∧ (L ++ T).length = d ∧ (∀ r ∈ R, r ∈ I) ∧
      I ≤ Ideal.span {x | x ∈ R} ⊔ M * I ∧
      (∃ Δ : Small K m, Δ ∉ M ∧ inc Δ = (stack m ((R ++ (L ++ T)).map inc)).det) ∧
      ∃ (W : List (Small K m)) (s u : Small K m), s ∉ M ∧ u ∉ M ∧
        List.Forall₂ (fun x y => ∃ n : ℕ, y = x^(n+1)) L W ∧ s*b-u*W.prod ∈ I

def entryAt (H : List (RingP K)) (d i : ℕ) : RingP K :=
  (H[i/(d+1)]?.getD 0) * coordP K (i%(d+1))
def ratio (τ : RingP K →+* F) (H : List (RingP K)) (d k : ℕ) : RingP K →+* F :=
  eval₂Hom (τ.comp C) (fun i => τ (entryAt H d i) / τ (entryAt H d k))

/-- Finite affine form of the geometric input. One ordered generating list, one
dense torus, and the conormal and crossing fibers on the projected ratio rings. -/
def Image (α : K) (q : Request) : Prop :=
  ∃ H : List (Small K (dimQ q+1)), H ≠ [] ∧ spanOne α q H ∧
    ∃ (F : Type) (_ : Field F) (τ : RingP K →+* F), RingHom.ker τ = ideal α [torusEq q] ∧
    ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q+1 →
      τ (entryAt (H.map inc) (dimQ q) (slot q v)) ≠ 0 →
      let m := H.length * (dimQ q+1)
      let r := ratio τ (H.map inc) (dimQ q) (slot q v)
      ∃ b : Small K m, inc b = readP α (boundary q v) ∧
        CrossingFibers (RingHom.ker (finiteMap r m)) (dimQ q) b

def General : Prop := ∀ {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {α : K}
  {q : Request}, InputData σ α q → Image α q → ProjectiveData α q ∧ LocalProblem α q

def Family : Prop := ∀ {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {α p : K}
  {a : State}, InputData σ α (ask a) → dimQ (ask a) = 3 → p ≠ 0 →
  readP α (graphP (ask a)) = square p →
    let c := (Moving.P : K)
    c ≠ 0 ∧ Listed α (ask a) (aux12 (C p * X 0) (X 1) (C c * X 2)) ∧
    ProjectiveData α (ask a) ∧ LocalProblem α (ask a)

def Narrow : Prop := ∀ {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {α p c : K}
  {q u : Request}, InputData σ α u → InputData σ α q → dimQ u = 3 → dimQ q = 3 →
  degreeP (graphP u) = 4 → readP α (graphP u) = C c * (X 0 - 1) * (1 + X 1) + X 2 →
  p ≠ 0 → c ≠ 0 → readP α (graphP q) = square p →
  OneCover α u (Triple 1 (X 0) (X 1) (X 2)) →
    Listed α q (three p c) ∧ ProjectiveData α q ∧ LocalProblem α q

def Repaired : Prop :=
  live offGrid = true ∧ ∀ (f : Solver) (k : ℕ), k < period56 offGrid →
    Required f (seedState offGrid k) ∧ Away (seedState offGrid k) ∧
    ∀ req : Required f (seedState offGrid k),
      let r := observed req
      letI := r.fld
      Bad req ∧ ProjectiveData r.α (ask (seedState offGrid k)) ∧ Here req

def Sq (req : Required f a) : Prop :=
  let r := observed req
  letI := r.fld
  dimQ (ask a) = 3 ∧ ∃ p : r.K, p ≠ 0 ∧ readP r.α (graphP (ask a)) = square p
def AtImage (req : Required f a) : Prop :=
  @Image (observed req).K (observed req).fld (observed req).α (ask a)

def Remainder (P : ∀ {f : Solver} {a : State}, Required f a → Prop)
    (req : Required f a) := Bad req → ¬ Sq req → P req

def AtRoots (P : ∀ {f : Solver} {a : State}, Required f a → Prop) : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ (d : Datum) (k : ℕ), live d = true → k < period56 d → Away (seedState d k) →
    (¬ ∃ j, j ∈ execute f (serve service) discriminant (seedState d k)) →
    ∀ req : Required f (seedState d k), Remainder @P req

def AtChildren (P : ∀ {f : Solver} {a : State}, Required f a → Prop) : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve service) discriminant t →
  ∀ j ∈ runOnce f (serve service) discriminant (install (payload t)),
  ∀ i ∈ (Ready.run (planOf j)).2, ∀ a ∈ openState (install (payload (false,i))),
    Away a → (¬ ∃ j', j' ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Remainder @P req

def OtherRoots (P : ∀ {f : Solver} {a : State}, Required f a → Prop) : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ (d : Datum) (k : ℕ), live d = true → k < period56 d → Away (seedState d k) →
    (¬ ∃ j, j ∈ execute f (serve service) discriminant (seedState d k)) →
    ∀ req : Required f (seedState d k), ¬ Sq req → P req

def OtherChildren (P : ∀ {f : Solver} {a : State}, Required f a → Prop) : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve service) discriminant t →
  ∀ j ∈ runOnce f (serve service) discriminant (install (payload t)),
  ∀ i ∈ (Ready.run (planOf j)).2, ∀ a ∈ openState (install (payload (false,i))),
    Away a → (¬ ∃ j', j' ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, ¬ Sq req → P req

def WithoutNewton : Prop :=
  (Roots ↔ OtherRoots @Here) ∧ (Children ↔ OtherChildren @Here) ∧
  (OtherRoots @AtImage → Roots) ∧ (OtherChildren @AtImage → Children)
def FallbackInput : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → ¬ Sq req → AtImage req
def Reduction : Prop := R31Faces66.NewtonStep →
  (Roots ↔ AtRoots @Here) ∧ (Children ↔ AtChildren @Here) ∧
  (AtRoots @AtImage → Roots) ∧ (AtChildren @AtImage → Children)
def Application : Prop := R31Faces66.NewtonStep → AtRoots @AtImage → AtChildren @AtImage →
  solveSpec → R31ShiftFreeze66.Full
def Direct : Prop := OtherRoots @AtImage → OtherChildren @AtImage → solveSpec → R31ShiftFreeze66.Full
def Target := Repaired ∧ Family ∧ Transport ∧ Narrow ∧ General ∧ Reduction ∧
  WithoutNewton ∧ (FallbackInput → R31Faces66.Fallback)
def Legal : Prop :=
  ∀ f : Solver, Required f (seedState offGrid 0) ∧ Away (seedState offGrid 0) ∧
    ∀ req : Required f (seedState offGrid 0), Bad req
def Miss : Prop :=
  B₂ (2:ℚ) 0 1 1 1 = 0 ∧ (1:ℚ)*1*1*(0*1+(2*1-0)*(0+1)) ≠ 0 ∧
  ((2:ℚ)*1-1)*(1+1)+(-2) = 0 ∧
  (3:ℚ)*(2*1-1)*(1+1)+(-2) ≠ 0
theorem legal : Legal := by
  intro f
  obtain ⟨req,away,bad⟩ := R31Faces66.observeOffGrid.2 f 0 (period_pos offGrid)
  exact ⟨req,away,fun h => (bad h).2.2⟩
theorem miss : Miss := by norm_num [Miss,B₂]
def Consume : Prop := Target → Application ∧ Direct
theorem useTarget (h : Target) : Application ∧ Direct :=
  ⟨fun good roots children hs =>
    R31Shift66.application ((h.2.2.2.2.2.1 good).2.2.1 roots)
      ((h.2.2.2.2.2.1 good).2.2.2 children) hs,
   fun roots children hs =>
    R31Shift66.application (h.2.2.2.2.2.2.1.2.2.1 roots)
      (h.2.2.2.2.2.2.1.2.2.2 children) hs⟩
#check (legal : Legal)
#check (miss : Miss)
#check Target
#check (useTarget : Consume)
#check (R31Shift66.application : Roots → Children → solveSpec → R31ShiftFreeze66.Full)
#check Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
#check IsLocalization.map_units
#check IsLocalization.eq_iff_exists
#check Submodule.smul_mem_pointwise_smul
#check Ideal.mul_mem_left
#check Matrix.exists_mulVec_eq_zero_iff
#check RingHom.quotientKerEquivRange
#check Ideal.mem_span_singleton
#check R31Model59.differential
#check R31Model59.ev_bound
#check RingHom.map_det
#check Ideal.mul_le
#check Ideal.mem_radical_iff
#check Ideal.IsPrime.mul_notMem
#check R31Glue63.LocalRows.contact
#check R31Lift65.presentation
#print Target
#print Application
#print R31ShiftFreeze66.Full
#print axioms useTarget
end R31Repair67
end
