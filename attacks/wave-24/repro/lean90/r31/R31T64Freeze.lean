import R31Glue63
import R31Pivots63
import R31Corner63
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Transport64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63
variable {K F A : Type} [Field K] [Field F] [CommRing A]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ ρ : RingP K →+* F} {l b : Site} {i j : Patch F}

def Strong (α : K) (q : Request) (s : Spec) (v : Pivot) (l : Site) :=
  Test α q s v l ∧ readP α (reducedP q l) ^ 6 ∈
    ideal α (boundary q v :: siteI q s v l)

def Seed (α : K) (q : Request) (s : Spec) (w : Pivot) (l : Site) :=
  Strong α q s w l ∧ X (slot q w) - 1 ∈ l.1.2.map (readP α)

def Sources (α : K) (q : Request) (s : Spec) (v : Pivot) :=
  ∀ Q : Ideal (RingP K), Q.IsPrime → ideal α (baseI q s v) ≤ Q →
    ∃ w ∈ pivots q s, X (slot q w) ∉ Q ∧ Avoid α (baseI q s w) (Seed α q s w)

def Move (α : K) (q : Request) (s : Spec) :=
  ∀ v ∈ pivots q s, ∀ Q : Ideal (RingP K), Q.IsPrime → ideal α (baseI q s v) ≤ Q →
    ∀ w ∈ pivots q s, X (slot q w) ∉ Q → Avoid α (baseI q s w) (Seed α q s w) →
      ∃ l, Strong α q s v l ∧ readP α l.1.1 ∉ Q

def Family : List ℕ := [5,6,8,9,16,17,28,30,32,40,35,43]

def Applied (α : K) (q : Request) :=
  ∃ h e : Polys, (∀ p ∈ h, Fits (dimQ q+1) p) ∧
    h.map (readP α) = (movingH K q).map inc ∧
    let s : Spec := ((h,e),[],0)
    Closure α q s ∧ Move α q s ∧
    (∀ v ∈ pivots q s, slot q v ∈ Family → Avoid α (baseI q s v) (Strong α q s v)) ∧
    ((∀ w ∈ pivots q s, slot q w ∈ R31Pivots63.Inc.sites →
      Avoid α (baseI q s w) (Seed α q s w)) → LocalProblem α q)

def Consumer := ∀ f : Solver, let r := observed (live_request f 1)
                             letI := r.fld
                             Applied r.α (movingQ 1)

def Full := ∀ f : Solver, let r := observed (live_request f 1)
                         letI := r.fld
                         LocalProblem r.α (movingQ 1)

def Controls :=
  (∀ p : ℚ, p ≠ 0 → R31Pivots63.G true p 0 0 0 ≠ 0) ∧
  (∀ a n h : ℚ, (1-a)*h=a*n → n=(1-a)*(n+h)) ∧
  (∃ a n h : ℚ, (1-a)*h=a*n ∧ 1-a=0 ∧ h ≠ 0) ∧
  (∃ a b c d l m n h x y t : ℚ, a*d*n*y=1 ∧ b*h-a*x=0 ∧ d*h-c*y=0 ∧
    d*m-c*n=0 ∧ l*(x-h)-m*t=0 ∧ l*(b-a)*y-a*n*t ≠ 0)
end R31Transport64
