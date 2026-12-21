import R31ModelData69

/-! Data on the biprojective closure of the graph of torus sections. -/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Histories70
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Image68 R31Model69

variable {K A k F : Type} [Field K] [CommRing A] [Field k] [Field F]
  {α : K} {q : Request} {d n : ℕ}

/-- Primality tested by products in A, allowing removal of factors away from ρ. -/
def PrimeHere (ρ : A →+* k) (a : A) : Prop :=
  ∀ b c, a ∣ b*c →
    (∃ u, ρ u ≠ 0 ∧ a ∣ u*b) ∨ (∃ u, ρ u ≠ 0 ∧ a ∣ u*c)

/-- A frame of scalar tangent vectors, with zero kernel on the parameters. -/
def Parameters (K : Type) [Field K] [Algebra K A] (ρ : A →+* k) (x : Fin d → A) : Prop :=
  (∀ i : Fin d, ∃ δ : A → k, DerivAt (K := K) ρ δ ∧
    ∀ j, δ (x j) = if i = j then 1 else 0) ∧
  ∀ δ : A → k, DerivAt (K := K) ρ δ → (∀ i, δ (x i) = 0) → ∀ a, δ a = 0

/-- Test support only on primes of A through the point, over its own residue field. -/
def Crosses (K : Type) [Field K] [Algebra K A] (d : ℕ) (Z : Ideal A → Prop) : Prop :=
  Algebra.FormallySmooth K A ∧
  ∀ (k : Type) [Field k] (ρ : A →+* k), Function.Surjective ρ →
    ∃ (x : Fin d → A) (I : Finset (Fin d)), Parameters K ρ x ∧
      (∀ i ∈ I, ρ (x i) = 0 ∧ PrimeHere ρ (x i)) ∧
      ∀ (P : Ideal A) [P.IsPrime], P ≤ RingHom.ker ρ → (Z P ↔ ∃ i ∈ I, x i ∈ P)

/-- Projective coordinate boundary and the actual-degree graph, before padding.
Only the second projective factor occurs. -/
def support (α : K) [Algebra K A] (q : Request) (v : Pivot) (c : ℕ → A) (P : Ideal A) : Prop :=
  let π : RingP K →+* A := eval₂Hom (algebraMap K A) (fun i => c (i % (dimQ q+1)))
  π (readP α (divisorP q v)) ∈ P ∨ π (actualHom α q v) ∈ P

def Cover (n : ℕ) (H : ℕ → Laurent α q) : Prop :=
  ∀ (M : Ideal (Laurent α q)) [M.IsMaximal], ∃ i < n, H i ∉ M

abbrev Coord (n l : ℕ) := Fin n ⊕ Fin l

def pairMap [Algebra K F] (t : Laurent α q →+* F) (n : ℕ) (H : ℕ → Laurent α q)
    (v : Pivot) : MvPolynomial (Coord n (dimQ q+1)) K →ₐ[K] F :=
  aeval (Sum.elim (fun i : Fin n => t (H i) / t (H v.1))
    (fun j : Fin (dimQ q+1) => t (column α q j) / t (column α q v.2)))

def rowVar (K : Type) [Field K] (n l i : ℕ) : MvPolynomial (Coord n l) K :=
  if h : i < n then X (Sum.inl ⟨i,h⟩) else 0
def colVar (K : Type) [Field K] (n l i : ℕ) : MvPolynomial (Coord n l) K :=
  if h : i < l then X (Sum.inr ⟨i,h⟩) else 0

/-- The chart ring is computed as a subalgebra of the generic field. -/
def ChartTest (t : Laurent α q →+* F) (n : ℕ) (H : ℕ → Laurent α q) (v : Pivot) : Prop :=
  letI : Algebra K F := (t.comp (scalar α q)).toAlgebra
  let e := pairMap t n H v
  let c := fun j => e.rangeRestrict (colVar K n (dimQ q+1) j)
  Crosses K (dimQ q) (support α q v c)

/-- The only choice is a basepoint-free linear system on the torus.
The domain instance is a proposition, and the fraction field is fixed. -/
def Resolved (α : K) (q : Request) : Prop :=
  ∃ (n : ℕ) (H : ℕ → Laurent α q), Cover n H ∧
    ∀ [IsDomain (Laurent α q)] (v : Pivot), v.1 < n → v.2 < dimQ q+1 →
      H v.1 ≠ 0 → ChartTest (algebraMap (Laurent α q) (FractionRing (Laurent α q))) n H v

def AtResolution {f : Solver} {a : State} (req : Required f a) : Prop :=
  @Resolved (observed req).K (observed req).fld (observed req).α (ask a)

def Joint : Prop := OnRoots @AtModification ∧ OnChildren @AtModification
def Histories : Prop := OnRoots @AtResolution → OnChildren @AtResolution → Joint
def Geometry : Prop := ∀ {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {α : K} {q : Request}, InputData σ α q → Resolved α q → Modification α q
def CoordinateFamily : Prop := ∀ {K : Type} [Field K] {σ : K →+* ℂ}
  {α : K} {q : Request}, Isolates (fieldQ q) (σ α) → 0 < dimQ q →
    Fits (dimQ q) (graphP q) → readP α q.2.2.2.1.1 = 0 → Resolved α q ∧ Modification α q
end R31Histories70
end
