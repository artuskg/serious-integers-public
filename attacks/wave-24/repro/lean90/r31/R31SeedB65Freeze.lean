import R31Transport64
set_option autoImplicit false
noncomputable section
namespace R31SeedB65Freeze
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63 R31Transport64
variable {K : Type} [Field K]

def Scope (α : K) (q : Request) (slots : List ℕ) :=
  ∀ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) →
    s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2) → Closure α q s →
    ∀ w ∈ pivots q s, slot q w ∈ slots →
      ∀ Q : Ideal (RingP K), Q.IsPrime → ideal α (baseI q s w) ≤ Q →
        Outside Q → Guard Q (slot q w) → ∃ l, Seed α q s w l ∧ readP α l.1.1 ∉ Q

def Target := ∀ f : Solver, let r := observed (live_request f 1)
                            letI := r.fld
                            letI := r.nf
                            Scope r.α (movingQ 1) [29,46,45,27]

def ConsumerB := ∀ f : Solver, let r := observed (live_request f 1)
                               letI := r.fld
                               letI := r.nf
                               Scope r.α (movingQ 1) [0,14,22,3,15] → LocalProblem r.α (movingQ 1)

/-- An actual prime at the triple crossing, with an actual seed at that prime. -/
def Legal (α : K) (q : Request) :=
  ∃ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) ∧
    s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2) ∧ Closure α q s ∧
    ∃ w ∈ pivots q s, slot q w = 29 ∧
    ∃ Q : Ideal (RingP K), Q.IsPrime ∧ ideal α (baseI q s w) ≤ Q ∧ Outside Q ∧
      Guard Q (slot q w) ∧ X 41 ∈ Q ∧ X 31 ∈ Q ∧
      ∃ l, Seed α q s w l ∧ readP α l.1.1 ∉ Q ∧ readP α (boundary q w) ∈ Q

/-- Rc with i = -1, j = k = 0. Dropping the second guard loses the plain cut. -/
def Miss (α : K) (q : Request) :=
  ∃ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) ∧
    s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2) ∧ Closure α q s ∧
    ∃ w ∈ pivots q s, slot q w = 45 ∧
    ∃ Q : Ideal (RingP K), Q.IsPrime ∧ ideal α (baseI q s w) ≤ Q ∧ Outside Q ∧
      (24 ≤ slot q w → X (slot q w-24) ∈ Q) ∧ ¬ Guard Q (slot q w) ∧
      X 33 + 1 ∈ Q ∧ X 46 ∈ Q ∧ X 47 ∈ Q ∧
      (X 33*X 47+C (Moving.P : K)*(1-X 33*X 46)*(1+X 33)) ∈ Q

def Checks := ∀ f : Solver, let r := observed (live_request f 1)
                            letI := r.fld
                            letI := r.nf
                            Legal r.α (movingQ 1) ∧ Miss r.α (movingQ 1)
end R31SeedB65Freeze
