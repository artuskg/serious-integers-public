import R31Glue63
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31General64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v : Pivot} {l : Site} {τ : RingP K →+* F} {i : Patch F}

def spanOne (α : K) (q : Request) (H : List (Small K (dimQ q+1))) : Prop :=
  (1 : RingP K) ∈ Ideal.span (insert (readP α (torusEq q))
    (Set.range (fun j : Fin H.length => inc (H.get j))))

def atCollision (m : K) : ℕ → K := fun j =>
  if j = 0 then 1 else if j = 1 then m else if j = 2 then -1 else 0

def Control (α : K) (q : Request) (s : Spec) : Prop :=
  ∃ J : Ideal (RingP K), J.IsPrime ∧ ideal α (baseI q s (0,0)) ≤ J ∧
    ∃ l : Site, Test α q s (0,0) l ∧ readP α l.1.1 ∉ J

def Miss (α : K) (q : Request) (s : Spec) (m : K) : Prop :=
  let J := RingHom.ker (MvPolynomial.eval (atCollision m))
  J.IsPrime ∧ ideal α (baseI q s (0,0)) ≤ J ∧
  (∀ l : Site, Frame α q s (0,0) l → readP α l.1.1 ∈ J) ∧
  ¬ Avoid α (baseI q s (0,0)) (Test α q s (0,0))

def Trial (α : K) (q : Request) (m : K) : Prop :=
  ∃ H : List (Small K (dimQ q+1)), H ≠ [] ∧ H.length = 1 ∧ spanOne α q H ∧
    ∃ h : Polys, (∀ p ∈ h, Fits (dimQ q+1) p) ∧ h.map (readP α) = H.map inc ∧
      ∃ e : Polys, let s : Spec := ((h,e),[],0)
                   Closure α q s ∧ (0,0) ∈ pivots q s ∧ widthQ q s = 4 ∧
                   Control α q s ∧ Miss α q s m

def Family : Prop :=
  ∀ (f : Solver) (M : ℕ), 0 < M →
    let r := observed (live_request f M)
    letI := r.fld
    let q := movingQ M
    Trial r.α q (M : r.K) ∧
    ∀ H : List (Small r.K (dimQ q+1)), H.length = 1 → spanOne r.α q H →
    ∀ h : Polys, (∀ p ∈ h, Fits (dimQ q+1) p) → h.map (readP r.α) = H.map inc →
    ∀ e : Polys, Closure r.α q ((h,e),[],0) → Miss r.α q ((h,e),[],0) (M : r.K)

def LiveTwo : Prop :=
  solveSpec → ∃ f : Solver, Partrec f ∧ Positive f ∧
    Required f (R31Roots57.seedState (Moving.datum 2) 0) ∧
    (let r := observed (live_request f 2)
     letI := r.fld
     Trial r.α (movingQ 2) (2 : r.K) ∧
       readP r.α (graphP (movingQ 2)) ≠
         C (Moving.P : r.K) * (X 0 - 1) * (1 + X 1) + X 2)

def FramesOnly (α : K) (q : Request) : Prop :=
  ∃ H : List (Small K (dimQ q+1)), H ≠ [] ∧ spanOne α q H ∧
    ∃ h : Polys, (∀ p ∈ h, Fits (dimQ q+1) p) ∧ h.map (readP α) = H.map inc ∧
      ∃ e : Polys, Closure α q ((h,e),[],0) ∧
        ∀ v ∈ pivots q ((h,e),[],0),
          Avoid α (baseI q ((h,e),[],0) v) (Frame α q ((h,e),[],0) v)

def AllFrames : Prop :=
  ∀ f : Solver, Partrec f → Positive f → ∀ a, ∀ req : Required f a,
    @FramesOnly (observed req).K (observed req).fld (observed req).α (ask a)

#check Family
#check LiveTwo
#check (AllFrames ↔ Uniform)
#check (AllFrames → solveSpec → SkolemPositivity.Statement)
#check R31Glue63.endpoint
end R31General64
end
