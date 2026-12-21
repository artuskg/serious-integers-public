import R31Centres67
import R31Repair67
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Plane68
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
variable {K F : Type} [Field K] [Field F] {α p r z : K} {σ : K →+* ℂ} {q u : Request}
  {s t : Spec} {v : Pivot} {f : Solver} {a : State} {H G : Rows K q}

/-- Multi-affine in the two base coordinates, with no support or rank assumption. -/
def box (A B C₀ D : K) : RingP K :=
  C A + C B * X 0 + (C C₀ * X 1 + C D * (X 0 * X 1)) + X 2

def InBox (g : RingP K) : Prop := ∃ A B C₀ D : K, g = box A B C₀ D

def node (p r z : K) : RingP K :=
  C z⁻¹ * (C p * X 0 - 1) * (1 + C r * X 1) + X 2

def SmallBox (req : Required f a) : Prop :=
  let o := observed req
  letI := o.fld
  InBox (readP o.α (graphP (ask a)))

def Target : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 → ¬ Sq req →
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a)

def Supplier : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 → ¬ Sq req →
    let o := observed req
    letI := o.fld
    Actual o.α (ask a) → ∃ W : Rows o.K (ask a), PowerRow (ask a) W ∧ Tower o.α (ask a) W

def Outside : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 → ¬ Sq req → ¬ SmallBox req →
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a)

/-- Affine base factors and the lifted (t,px-1) pencil with its y chart.
    The factor xy/z gives an exact power row on the torus. -/
def baseRows (q : Request) (p r : K) : Rows K q :=
  let x : Small K (dimQ q+1) := C p * X 0
  let y : Small K (dimQ q+1) := C r * X ⟨min 1 (dimQ q),by omega⟩
  tensorRows q [1,x] [1,y]

def pencil (q : Request) (p r z : K) : Rows K q :=
  let x : Small K (dimQ q+1) := X 0
  let y : Small K (dimQ q+1) := X ⟨min 1 (dimQ q),by omega⟩
  let t₀ : Small K (dimQ q+1) := X ⟨min 2 (dimQ q),by omega⟩
  let b := C p * x - 1
  let d := C z⁻¹ * x * y
  [x*y*t₀,d*b,d*(b*(C r*y))]

def lastRows (q : Request) (p r z : K) : Rows K q :=
  tensorRows q (baseRows q p r) (pencil q p r z)

/-- No second existential choice of rows in the simultaneous comparison. -/
def AllEnc (α : K) (q : Request) (W : Rows K q) : Prop :=
  ∃ (L : Type) (_ : Field L) (τ : RingP K →+* L),
    RingHom.ker τ = ideal α [torusEq q] ∧
    ∀ h e : Polys, h.map (readP α) = W.map inc →
      let t : Spec := ((h,e),[],0)
      Closure α q t → ∀ v ∈ pivots q t,
      let I := ideal α (baseI q t v)
      ImageIdeal α q W v I ∧ ((1 : RingP K) ∉ I →
        (∃ ρ : RingP K →+* L, Ratio α q W v τ ρ ∧ RingHom.ker ρ = I) ∧
        LocalData I (widthQ q t) (dimQ q) (readP α (boundary q v)))

def Realized (α : K) (q : Request) (p r z : K) : Prop :=
  let W := baseRows q p r
  let V := lastRows q p r z
  W.length = 4 ∧ V.length = 12 ∧ PowerRow q W ∧ PowerRow q (pencil q p r z) ∧
  Extend q W V ∧ PowerRow q V ∧ NoBase α q V ∧ OnImages α q V ∧ AllEnc α q V ∧
  Correction α q V ∧ Tower α q W ∧ ProjectRows α q ∧ Simultaneous α q ∧
  ProjectiveData α q ∧ LocalProblem α q

def BoxLaw : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] {β : L} {ι : L →+* ℂ} {a : State},
    InputData ι β (ask a) → dimQ (ask a) = 3 →
    let g := readP β (graphP (ask a))
    Singular g → InBox g → ∃ p r z : L, p ≠ 0 ∧ r ≠ 0 ∧ z ≠ 0 ∧
      g = node p r z ∧ Realized β (ask a) p r z

def silent : Solver := fun _ => Part.none
def sample := dataOf Moving.coeffs (Moving.seq 1 2) 0
def LiveCase (d : Datum) (take : Bool) : Prop :=
  live d = true ∧ 0 < period56 d ∧
    let a := seedState d 0
    Away a ∧ (¬ ∃ j, j ∈ execute silent (serve service) discriminant a) ∧
    ∃ req : Required silent a, Bad req ∧ dimQ (ask a) = 3 ∧ SmallBox req ∧
      (if take then ¬ Sq req else Sq req)
def LegalCase := LiveCase sample true
def NearCase := LiveCase R31Faces66.offGrid false

def Joint : Prop := Target → PlaneFallback
def Consumer : Prop := Target → SplitFallback → Criterion → HighRoots → HighChildren →
  solveSpec → R31ShiftFreeze66.Full
def EndUse : Prop := Target → SplitFallback → R31Faces66.NewtonStep → HighRoots →
  HighChildren → solveSpec → SkolemPositivity.Statement

end R31Plane68
end
