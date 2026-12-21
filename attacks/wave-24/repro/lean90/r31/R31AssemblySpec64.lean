import R31Corner63
import R31Pivots63
import R31Glue63

/-! Statements for assembly on one ordered encoding. A raw witness and its
own site travel together, even when several sites share an underlying patch. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Assembly64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Corner63 (Omit OrderedSite Shape)
open R31Pivots63 (V Mode Made)
variable {K F : Type} [Field K] [Field F] {α p : K} {σ : K →+* ℂ}
  {q : Request} {s : Spec} {τ : RingP K →+* F} {v : Pivot} {l : Site} {i : Patch F}

inductive Key where
  | ar (a : Bool) (k : Omit)
  | side (e : Bool) (m : Mode)

def Key.atPivot : Key → Pivot
  | .ar _ _ => (1,0)
  | .side b _ => V b

def Key.den (p : K) : Key → RingP K
  | .ar a k => R31Corner63.cut a k (C p) (X 5) (X 6) (X 0)
  | .side b m => R31Pivots63.siteP b m (C p) X

def keys : List Key :=
  [.ar false .gamma, .ar false .ell, .ar false .d, .ar true .gamma, .ar true .ell, .ar true .d,
   .side false .plain, .side false .last, .side true .plain, .side true .last, .side true .middle]

def three : List Pivot := [(1,0),(9,3),(11,3)]

def Origin (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec) (p : K)
    (l : Site) (i : Patch F) : Key → Prop
  | .ar a k => OrderedSite α p a k l ∧ Shape τ p a k i
  | .side b m => R31Pivots63.Cut α b m p l ∧ Made τ α q s p i ∧
      (readP α (reducedP q l))^6 ∈ ideal α (boundary q (V b) :: siteI q s (V b) l) ∧
      i.d = degreeP (padAt (slot q (V b)) l.1.1)+1 ∧
      i.h = i.u * atT τ α (substP (fieldQ q) (embedP q s) (padAt (slot q (V b)) l.1.1))

def bump (l : Site) := degreeP l.1.1 + 1

structure Entry (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec) (p : K) (k : Key) where
  site : Site
  raw : Patch F
  origin : Origin τ α q s p site raw k
  word : readP α site.1.1 = k.den p
  src : LocalFrame τ α q s k.atPivot site raw
  ker : RingHom.ker src.ρ = ideal α (both q s k.atPivot site)
  inverse : src.ρ (X 48) * src.ρ (readP α site.1.1) = 1
  chart : Chart τ α q s k.atPivot site (padPatch raw (bump site))
  same : chart.ρ = src.ρ
  principal : tag (padPatch raw (bump site)) (padPatch raw (bump site)) = tag raw raw
  test : Test α q s k.atPivot site

abbrev Family (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec) (p : K) :=
  ∀ k : Key, Entry τ α q s p k

def piece (t : Family τ α q s p) (k : Key) := padPatch (t k).raw (bump (t k).site)

def Common (T : Subring F) (L : List (Patch F)) : Prop :=
  Compatible T L ∧ ∃ n : ℕ, ∀ i ∈ L, ∃ x ∈ T, (∀ j ∈ L, valueAt j n x ∈ j.R) ∧
    ∃ a : ℕ, valueAt i n x = tag i i ^ a

def Essential (t : Family τ α q s p) : Prop :=
  ∀ k ∈ keys, ∃ J : Ideal (RingP K), J.IsPrime ∧ ideal α (baseI q s k.atPivot) ≤ J ∧
    readP α (t k).site.1.1 ∉ J ∧
    ∀ b : Key, b.atPivot = k.atPivot → readP α (t b).site.1.1 ∉ J → b = k

def CornerPrime (t : Family τ α q s p) : Prop :=
  let l := (t (.ar false .gamma)).site
  ∃ J : Ideal (RingP K), J.IsPrime ∧ ideal α (siteI q s (1,0) l) ≤ J ∧
    readP α l.1.1 ∉ J ∧ X 5 ∈ J ∧ X 6 ∈ J ∧ X 0 ∈ J ∧ X 5 * X 6 ∈ J ∧ X 49 ∈ J

def Worked (t : Family τ α q s p) : Prop :=
  let L := keys.map (piece t)
  L.length = 11 ∧ Common (reg τ (dimQ q+1)) L ∧
  (∀ v ∈ three, v ∈ pivots q s ∧ Covers τ α q s (· ∈ L) v ∧
    Avoid α (baseI q s v) (Test α q s v)) ∧
  Essential t ∧ CornerPrime t

def Rest (α : K) (q : Request) (s : Spec) : Prop :=
  ∀ v ∈ pivots q s, v ∉ three → Avoid α (baseI q s v) (Test α q s v)

def Joined (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec) (p : K) : Prop :=
  (∀ v ∈ pivots q s, Ar.available τ α q s v) ∧
  (pivots q s).length = 48 ∧ ((pivots q s).filter fun v => v ∉ three).length = 45 ∧
  (∀ L : List (Patch F), (∀ i ∈ L, ∃ v l, Nonempty (Chart τ α q s v l i)) →
    Common (reg τ (dimQ q+1)) L) ∧ ∃ t : Family τ α q s p, Worked t

def AtEncoding (τ : RingP K →+* F) (α : K) (q : Request) (h e : Polys) (p : K) : Prop :=
  let s : Spec := ((h,e),[],0)
  Joined τ α q s p ∧
    (Rest α q s → LocalProblem α q ∧ Relative α q ∧
      ∃ L : List (Patch F), (∀ v ∈ pivots q s, Covers τ α q s (· ∈ L) v) ∧
        Common (reg τ (dimQ q+1)) L)

/-- The existential clause supplies an actual instance of the following universal. -/
def Assembly (f : Solver) : Prop :=
  let r := observed (live_request f 1)
  letI := r.fld
  let q := movingQ 1
  let H := movingH r.K q
  let p := (Moving.P : r.K)
  ∃ (F : Type) (_ : Field F) (τ : RingP r.K →+* F),
    RingHom.ker τ = ideal r.α [torusEq q] ∧ H.length = 12 ∧ H ≠ [] ∧
    (1 : RingP r.K) ∈ Ideal.span (insert (readP r.α (torusEq q))
      (Set.range (fun j : Fin H.length => inc (H.get j)))) ∧
    (∃ h : Polys, (∀ z ∈ h, Fits (dimQ q+1) z) ∧ h.map (readP r.α) = H.map inc ∧
      ∃ e : Polys, Closure r.α q ((h,e),[],0) ∧ AtEncoding τ r.α q h e p) ∧
    ∀ h : Polys, (∀ z ∈ h, Fits (dimQ q+1) z) → h.map (readP r.α) = H.map inc →
      ∀ e : Polys, Closure r.α q ((h,e),[],0) → AtEncoding τ r.α q h e p

def Remaining (f : Solver) : Prop :=
  let r := observed (live_request f 1)
  letI := r.fld
  let q := movingQ 1
  ∃ h : Polys, (∀ z ∈ h, Fits (dimQ q+1) z) ∧ h.map (readP r.α) = (movingH r.K q).map inc ∧
    ∃ e : Polys, Closure r.α q ((h,e),[],0) ∧ Rest r.α q ((h,e),[],0)

def MovingResult (f : Solver) : Prop :=
  let r := observed (live_request f 1)
  letI := r.fld
  Remaining f → LocalProblem r.α (movingQ 1) ∧ Relative r.α (movingQ 1)

def OtherRequests : Prop :=
  ∀ f : Solver, Partrec f → Positive f → ∀ a, a ≠ R31Roots57.seedState (Moving.datum 1) 0 →
    ∀ req : Required f a, @LocalProblem (observed req).K (observed req).fld (observed req).α (ask a)

def MovingInputs : Prop := ∀ f : Solver, Partrec f → Positive f → Remaining f

def ServiceResult : Prop :=
  Partrec service ∧ ∀ f : Solver, Partrec f → Positive f → ∀ a, Required f a →
    let q := ask a
    Algebraic q ∧ ∃ h ∈ service q, Equations q h ∧ ∃ u : Cert, verify q u = true ∧
      h = extract q u ∧ fill q h = R31Graph57.Request.data (minimal a.2.1) (dimQ q)
        (positives q u.1.1) (negatives q u.1.1) (embedP q u.1.1) (forms q u.1.1)
        (primeGuard q u.1.1 u.2.1) (dim a.2.1) a.1.2.2.1
        (R31Query57.allowance a.2.1 a.2.2.1 a.2.2.2.2.1)

def Consumer : Prop :=
  MovingInputs → OtherRequests → solveSpec →
    R31Glue63.Uniform ∧ ServiceResult ∧ Frozen.Statement ∧ SkolemPositivity.Statement

def Trials : Prop :=
  (∀ p : ℚ, p ≠ 0 →
    let u : ℚ := 0
    let j := p
    let y : ℚ := -2
    let γ := j+p*(1+y)
    u*j = 0 ∧ (1+u)*y ≠ 0 ∧ (1+u)*y*j⁻¹ ≠ 0 ∧ γ = 0 ∧ 1+p*j⁻¹*(1+y) = 0 ∧
      Matrix.det !![j,u,0; 0,-(j⁻¹)^2,0; 0,-γ*(j⁻¹)^2,j⁻¹] ≠ 0) ∧
  (∀ (K : Type) [Field K] (α : K),
    let ev₀ := MvPolynomial.eval (fun i : ℕ => if i = 1 then (1 : K) else 0)
    degreeP (atom 1) = 1 ∧ ev₀ (readP α (padAt 0 (atom 1))) = 1 ∧ ev₀ (X 0) = 0 ∧
      (¬ ∃ z : K, ev₀ (readP α (padAt 0 (atom 1))) = z * ev₀ (X 0)) ∧
      ev₀ (X 0 * readP α (padAt 0 (atom 1))) = 0 ∧ (¬ ∃ i : Patch K, i.u = ev₀ (X 0)))

def Target : Prop := (∀ f : Solver, Assembly f ∧ MovingResult f) ∧ Trials ∧ Consumer
end R31Assembly64
end
