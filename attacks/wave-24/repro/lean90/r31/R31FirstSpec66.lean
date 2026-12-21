import R31Join65
import R31Lift65
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31First66
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Join65
open R31Model59 (ev tangent)
variable {K F R S : Type} [Field K] [Field F] [CommRing R] [CommRing S]
  {α m p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {l : Site}

/-- Order as in the direct presentation. -/
inductive Face where
  | xt | btg | bty | lw | dd | xb
  deriving DecidableEq
open Face
def corrected : Face → Bool
  | lw | dd => true
  | _ => false

def av (m x u v : R) := x*v-(m+1)-(m+1)*(x-m)*u
def gv (m p x y t : R) := t+p*(x-m)*(1+y)
def lv (m x : R) := 3*m*(2*(x-m)-1)
def wv (m p x y u v : R) := 3*m*(x-m-1)+p*av m x u v*(1+y)
def tv (m x v : R) := x*v-(m+1)
def bv (m p x v : R) := -(m+1)*(x-m)^2-p*(x-m)*tv m x v
def dv (m p x y t : R) := 3*m*t+p*lv m x*(1+y)

def first (c : Bool) (m x y t u v : R) :=
  if c then 3*m*(x-m-1)*u-av m x u v*(y-1) else t*u-(x-m)*(y-1)
def second (m x t u v : R) := t*av m x u v-3*m*(x-m)*(x-m-1)
def eqns (c : Bool) (m : R) (z : ℕ → R) : List R :=
  [z 0-1,z 5-z 4*z 1,z 6-z 4*z 2,z 7-z 4*z 3,
   z 9-z 8*z 1,z 10-z 8*z 2,z 11-z 8*z 3,
   first c m (z 1) (z 2) (z 3) (z 4) (z 8),second m (z 1) (z 3) (z 4) (z 8)]
def den (i : Face) (m p : R) (z : ℕ → R) :=
  let x := z 1
  let y := z 2
  let t := z 3
  let b := x-m
  let g := gv m p x y t
  match i with
  | xt => x*t
  | btg => b*t*g*tv m x (z 8)
  | bty => b*t*y*bv m p x (z 8)
  | lw => x*(b-1)*lv m x*wv m p x y (z 4) (z 8)
  | dd => x*(b-1)*dv m p x y t
  | xb => x*b*y*g*lv m x

def edge (i : Face) (m p : R) (z : ℕ → R) : List R :=
  match i with
  | xt => [z 2,gv m p (z 1) (z 2) (z 3)]
  | btg => [z 1,z 2]
  | bty => [z 1,gv m p (z 1) (z 2) (z 3)]
  | lw => [z 2,z 3]
  | dd => [z 2,z 3,wv m p (z 1) (z 2) (z 4) (z 8)]
  | xb => [z 3]
def free (i : Face) (m : R) (z : ℕ → R) : List R :=
  match i with
  | xt => [z 1]
  | btg | bty => [z 8]
  | lw => [av m (z 1) (z 4) (z 8)]
  | dd => []
  | xb => [av m (z 1) (z 4) (z 8),z 4]

/-- Original column order z,x,y,t,u,ux,uy,ut,v,vx,vy,vt. -/
def signedJ (i : Face) (m p : R) (z : ℕ → R) :=
  let x := z 1
  let t := z 3
  let b := x-m
  match i with
  | xt => -(x*t^2)
  | btg => t*tv m x (z 8)
  | bty => -(t*bv m p x (z 8))
  | lw => -(x*(3*m)*(b-1)*lv m x)
  | dd => -(x*(3*m)*(b-1)*dv m p x (z 2) t)
  | xb => -(x*b*lv m x)
def signedPull (i : Face) (m : R) (z : ℕ → R) :=
  if corrected i then -(z 1*z 3*(3*m)*(z 1-m-1)) else -(z 1*z 3^2)

structure WordsAt (α m p : K) (i : Face) (l : Site) : Prop where
  site : readP α l.1.1 = den i (C m) (C p) X
  rows : l.1.2.map (readP α) = eqns (corrected i) (C m) X
  branch : l.2.1.1.map (readP α) = edge i (C m) (C p) X
  fill : l.2.1.2.map (readP α) = free i (C m) X
  fits : ∀ a ∈ l.1.1 :: (l.1.2 ++ (l.2.1.1 ++ l.2.1.2)), Fits 12 a

def Identical (α : K) (q : Request) (s : Spec) (l : Site) :=
  ideal α (inverseEq (fieldQ q) l.1.1 (widthQ q s) :: l.1.2) = ideal α (siteI q s (0,0) l)
def Signed (α m p : K) (q : Request) (s : Spec) (i : Face) (l : Site) :=
  let π := Ideal.Quotient.mk (ideal α (siteI q s (0,0) l))
  π (readP α (frameJ q s l)) = π (signedJ i (C m) (C p) X) ∧
    IsUnit (π (readP α (frameJ q s l))) ∧
    π (readP α (pullJ q s (0,0) l)) = π (signedPull i (C m) X) ∧
    π (readP α (reducedP q l)) ∣ π (readP α (boundary q (0,0))) ∧
    π (readP α (boundary q (0,0))) ∣ π (readP α (reducedP q l))^2

def Six (α m p : K) (q : Request) (s : Spec) :=
  ∃ L : Face → Site,
    (∀ i, WordsAt α m p i (L i) ∧ Identical α q s (L i) ∧ Signed α m p q s i (L i) ∧
      Frame α q s (0,0) (L i) ∧ Test α q s (0,0) (L i)) ∧
    ∀ J : Ideal (RingP K), J.IsPrime → ideal α (baseI q s (0,0)) ≤ J →
      ∃ i, readP α (L i).1.1 ∉ J

def Direct : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] {β : L} {ρ : L →+* ℂ} {M : ℕ},
    0 < M → InputData ρ β (movingQ M) → ∀ b : Spec, SetUp β (M : L) (movingQ M) b →
      Six β (M : L) (Moving.P : L) (movingQ M) b

def Eleven :=
  ∀ f : Solver, Partrec f → Positive f → ∀ M : ℕ, 1 < M →
    let r := observed (live_request f M)
    letI := r.fld
    let u := movingQ M
    ∀ h e : Polys, let b : Spec := ((h,e),[],0)
      SetUp r.α (M : r.K) u b →
        ∀ v ∈ pivots u b, v ≠ (0,0) → Avoid r.α (baseI u b v) (Test r.α u b v)

def Target := Direct ∧ (Remainder12 ↔ Eleven)

def StrongUse :=
  Result ∧ ∃ f : Solver, Partrec f ∧
    (∀ u (P : OAI.NumberTheory.EffectiveVojta.Solvers.Problem) (a : P.K), P.Encoded a u →
      ∃ e C, (e,C) ∈ f u ∧ 0 < C ∧ P.Solved a e C) ∧
    R31Assembly64.Assembly f ∧ AllAt f ∧ R31Assembly64.Remaining f ∧
    (let r := observed (live_request f 1)
     letI := r.fld
     LocalProblem r.α (movingQ 1) ∧ Relative r.α (movingQ 1)) ∧
    (∀ a, Required f a → ∃ r ∈ service (ask a), Equations (ask a) r)
def Consumer66 := NineInput → Eleven → Roots → Children → solveSpec → SkolemPositivity.Statement
def Strong66 := NineInput → Eleven → Roots → Children → solveSpec → StrongUse

end R31First66
end
