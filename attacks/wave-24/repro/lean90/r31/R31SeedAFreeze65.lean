import R31Transport64
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31SeedA65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63 R31Transport64
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ r : RingP K →+* F} {l : Site}

def Restrict (α : K) (q : Request) (L : List ℕ) :=
  ∀ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) →
    s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2) → Closure α q s →
    ∀ w ∈ pivots q s, slot q w ∈ L →
      ∀ Q : Ideal (RingP K), Q.IsPrime → ideal α (baseI q s w) ≤ Q →
        Outside Q → Guard Q (slot q w) → ∃ l, Seed α q s w l ∧ readP α l.1.1 ∉ Q

def Assigned := ∀ f : Solver,
  let r := observed (live_request f 1)
  letI := r.fld
  letI := r.nf
  let q := movingQ 1
  Restrict r.α q [0,14,22,3,15]

def ConsumerA := ∀ f : Solver,
  let r := observed (live_request f 1)
  letI := r.fld
  letI := r.nf
  let q := movingQ 1
  Restrict r.α q [29,46,45,27] → LocalProblem r.α q

/-- A point of the actual base at 14. Normalization at 22 gives X=1, j=-p,
k=0 and g'=0. Both a surviving 22-cut and the original target head are required. -/
def Trial (α p : K) (q : Request) (s : Spec) :=
  ∃ r : RingP K →+* K, (RingHom.ker r).IsPrime ∧
    (3,2) ∈ pivots q s ∧ slot q (3,2) = 14 ∧
    ideal α (baseI q s (3,2)) ≤ RingHom.ker r ∧ Outside (RingHom.ker r) ∧
    Guard (RingHom.ker r) (slot q (3,2)) ∧ r (X 22) ≠ 0 ∧ r (C p) = p ∧
    let t := norm r (r (X 22))⁻¹
    t (X 46) = 1 ∧ t (X 10) = 0 ∧ t (X 14) = -p ∧
    t (X 14) + p*(1+t (X 10)) = 0 ∧ t (X 46)*t (X 14) ≠ 0 ∧
    (∃ a, Seed α q s (5,2) a ∧ t (readP α a.1.1) ≠ 0) ∧
    ∃ b, Seed α q s (3,2) b ∧ r (readP α b.1.1) ≠ 0 ∧
      b.1.2.head? = some (subP (atom 14) unitP)

def Legal := ∀ f : Solver,
  let r := observed (live_request f 1)
  letI := r.fld
  letI := r.nf
  let q := movingQ 1
  ∃ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) ∧
    s.1.1.map (readP r.α) = aux12 (X 0) (X 1) (X 2) ∧ Closure r.α q s ∧
    Trial r.α (Moving.P : _) q s

/-- At the same normalized point the jk cut vanishes, whereas the gk cut survives. -/
def Miss := ∀ (K : Type) [Field K] (p : K), p ≠ 0 →
  ∃ i j k : K, k^3=0 ∧ (1+i)*i*j=0 ∧
    (1+i)*(j+p*(1+k)) = 0 ∧ (1+i)*j ≠ 0 ∧ j = -p
end R31SeedA65
end
