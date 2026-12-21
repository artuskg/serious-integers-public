import R31Faces66
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Fan67
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65 R31Faces66
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace

abbrev Z (d : ℕ) := Fin d → ℤ
abbrev Dual (d : ℕ) := Z d →ₗ[ℤ] ℤ
abbrev Iso (d : ℕ) := Z d ≃ₗ[ℤ] Z d
abbrev Ix (q : Request) (W : List Words) := Fin (columns q W).length

variable {d : ℕ}
def unitVec (i : Fin d) : Z d := fun j => if j = i then 1 else 0
def powerZ (d : ℕ) (a : Power) : Z d := fun i => a i.val
def beta (q : Request) (W : List Words) (j : Ix q W) (i : Fin (dimQ q)) : ℕ :=
  ((columns q W).get j).count i.val
def betaZ (q : Request) (W : List Words) (j : Ix q W) : Z (dimQ q) :=
  fun i => beta q W j i

/-- Ordered slots, including repetitions. The support is collected in the coefficient field. -/
def Data (q : Request) (S : Finset Power) (W : List Words) : Prop :=
  ∀ w : Ix q W, ∃ (v : Ix q W) (e : Fin (dimQ q) → Ix q W)
    (N : Iso (dimQ q)) (b : Power) (n : ℕ) (u : Ix q W → ℕ),
    Function.Injective e ∧ (∀ i, e i ≠ v) ∧
    (∀ j, 0 ≤ N (betaZ q W j - betaZ q W v)) ∧
    (∀ i, N (betaZ q W (e i) - betaZ q W v) = unitVec i) ∧
    b ∈ S ∧ (∀ a ∈ S, 0 ≤ N (powerZ (dimQ q) a - powerZ (dimQ q) b)) ∧
    0 < n ∧ (∑ j, u j) = n ∧ 0 < u v ∧
    ∀ i, (∑ j, u j * beta q W j i) = n * beta q W w i

structure Cone (d : ℕ) where
  v : Z d
  N : Iso d

def Cone.row (A : Cone d) (i : Fin d) : Dual d :=
  (LinearMap.proj i).comp A.N.toLinearMap
def Cone.edge (A : Cone d) (i : Fin d) : Z d := A.N.symm (unitVec i)
def Cone.has (A : Cone d) (r : Dual d) : Prop := ∃ i, A.row i = r

/-- Lower supports, exact incidences and completeness on the dual lattice. -/
structure Regular (F : Finset (Cone d)) : Prop where
  nonneg : ∀ A ∈ F, 0 ≤ A.v
  lower : ∀ A ∈ F, ∀ B ∈ F, ∀ i, A.row i A.v ≤ A.row i B.v
  tight : ∀ A ∈ F, ∀ B ∈ F, ∀ i, A.row i A.v = A.row i B.v → B.has (A.row i)
  cover : ∀ l : Dual d, ∃ A ∈ F, ∀ i, 0 ≤ l (A.edge i)

def delta (d : ℕ) : Finset (Z d) := insert 0 (Finset.univ.image unitVec)
def Common (F : Finset (Cone d)) (T : Finset (Z d)) : Prop :=
  ∀ A ∈ F, ∃ x ∈ T, ∀ y ∈ T, 0 ≤ A.N (y - x)
def pointSet (A : Cone d) : Finset (Z d) :=
  insert A.v (Finset.univ.image fun i => A.v + A.edge i)
def wordZ (d : ℕ) (w : Words) : Z d := fun i => w.count i.val
def Sparse (q : Request) (S : Finset Power) (W : List Words) : Prop :=
  ∃ F : Finset (Cone (dimQ q)), Regular F ∧ Common F (delta (dimQ q)) ∧
    Common F (S.image (powerZ (dimQ q))) ∧
    (W.map (wordZ (dimQ q))).Nodup ∧
    (W.map (wordZ (dimQ q))).toFinset = F.biUnion pointSet ∧
    W.length ≤ F.card * (dimQ q + 1)

def Produce : Prop := ∀ (q : Request) (S : Finset Power), S.Nonempty →
  ∃ W, Legal q W ∧ Data q S W ∧ Sparse q S W

def Realized {f : Solver} {a : State} (req : Required f a) : Prop :=
  let r := observed req
  letI := r.fld
  let q := ask a
  let g := readP r.α (graphP q)
  g ≠ 0 ∧ (∀ b ∈ g.support, ∀ i, dimQ q ≤ i → b i = 0) ∧
    ∃ W, Legal q W ∧ Data q g.support W ∧ Sparse q g.support W ∧ Menu r.α q W

def Realize : Prop := ∀ (f : Solver) a (req : Required f a), Realized req

/-- Outstanding polynomial implication at the very same observation. -/
def Clearing : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, ¬ Bad req →
      let r := observed req
      letI := r.fld
      let q := ask a
      ∀ W, Legal q W → Data q (readP r.α (graphP q)).support W →
        ∀ h e : Polys, let s : Spec := ((h,e),[],0)
          Pack r.α q W s → ∀ v ∈ pivots q s,
            LocalData (ideal r.α (baseI q s v)) (widthQ q s) (dimQ q) (readP r.α (boundary q v))

def Application : Prop :=
  Result ∧ ∃ f : Solver, Partrec f ∧
    (∀ u (P : OAI.NumberTheory.EffectiveVojta.Solvers.Problem) (a : P.K), P.Encoded a u →
      ∃ e C, (e,C) ∈ f u ∧ 0 < C ∧ P.Solved a e C) ∧
    R31Assembly64.Assembly f ∧ AllAt f ∧ R31Assembly64.Remaining f ∧
    (let r := observed (live_request f 1)
     letI := r.fld
     LocalProblem r.α (movingQ 1) ∧ Relative r.α (movingQ 1)) ∧
    (∀ a, Required f a → ∃ r ∈ service (ask a), Equations (ask a) r)

def UseFan : Prop := Realize ∧ (Clearing → NewtonStep) ∧
  (Clearing → ResidualRoots → ResidualChildren → solveSpec → Application)

end R31Fan67
end
