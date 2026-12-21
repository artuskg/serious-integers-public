import R27Trace70Apply
import Maps70Apply

/-! Fixed within the inherited environment. Controls concern the indicated components.
They do not assert reachability of the full selected sector. -/
noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open R27Balance69 Polynomial IntermediateField
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8000

namespace R27Connected71.Lock
local notation "F" => R27Pencil59.K

/-- Exact sector and actual realization, with no free tower or replaced pencil. -/
def Target : Prop :=
  R27Transverse67.Work R27Transverse67.tails67 fun _ _ _ Y P =>
    ¬Composed Y → RigidPole Y → ¬Y.big →
      ∀ (p : R27Transverse67.Pair Y) (h : Numerical p),
        (∀ x, PrincipalPair p (realized p h).frame x) →
          ∃ d : Connected.Data p P, Nonempty (Connected.MarksData d) ∧ Connected.Descent d

theorem exactTarget : Target ↔ R27Balance69.Geometry R27Transverse67.tails67 := Iff.rfl

def Remaining : Prop :=
  R27Trace70.RankWork R27Transverse67.tails67 →
  R27Composed67.GeometricInput R27Composed67.tails67 → Row27.TVSpec →
  R27Real66.Residual R27Composed67.tails67 → PolynomialValues.Statement

theorem consume (w : Target) : Remaining :=
  fun r => R27Trace70.rankSelected r w

/-- Intermediate field goal, including both directions for *all* elements of
the plane field. The embedding of the original base changes by σ. -/
def Generic : Prop :=
  ∀ {f : R} {Y : Seat59.Fixed f} (p : R27Transverse67.Pair Y),
    ∃ (t : F) (tr : Transcendental ℚ t) (σ : T →+* T),
      σ.Finite ∧ Connected.embed t tr (σ (rationalInc X)) = p.q ∧
      (∀ x : F, IsAlgebraic ℚ⟮p.q⟯ x ↔ x ∈ ℚ⟮t⟯) ∧
      (Connected.embed t tr).comp σ = Connected.embed p.q p.trans

/-- The smoothness test is on the actual pullback. -/
def SmoothGoal : Prop :=
  ∀ {f : R} {Y : Seat59.Fixed f} (P : Extension Y) (u : Y.G.X ⟶ P.T)
    (t : F), Transcendental ℚ t →
    spMap inc ≫ Y.G.base.ι ≫ u = spMap (aeval (R := ℚ) t).toRingHom ≫ P.chart →
    Smooth (pullback.snd u (eta P))

def Legal : Prop :=
  let v : R := MvPolynomial.X 0
  Transcendental ℚ (inc v) ∧ R27Maps70.LineSolve v ∧
    Nonempty (FibreRing v ≃ₐ[E v] Polynomial (E v)) ∧
    ∃ (σ : T →+* T), σ.Finite ∧ ∀ h : Transcendental ℚ (inc v),
      Connected.embed (inc v) h (σ (rationalInc X)) = inc v

theorem legal : Legal := by
  let v : R := MvPolynomial.X 0
  have tr : Transcendental ℚ v := R27Pencil59.nonconstant (by
    intro c e
    have d := congrArg MvPolynomial.totalDegree e
    simp [v] at d)
  have ht : Transcendental ℚ (inc v) := by
    apply transcendental_iff_injective.mpr
    intro a b e
    rw [aeval_algebraMap_apply,aeval_algebraMap_apply] at e
    exact transcendental_iff_injective.mp tr (inc_injective e)
  exact ⟨ht,Maps70Apply.linear.1,R27Maps70.recoverLine Maps70Apply.linear.1,
    RingHom.id T,RingHom.Finite.of_surjective _ Function.surjective_id,
    fun h => (Connected.embedEq (inc v) h X).trans (aeval_X _)⟩

/-- Keeping the polynomial evaluation equation alone accepts the zero choice.
No field homomorphism on the actual generic base can have that value. -/
def Near : Prop :=
  (∃ e : ℚ[X] →+* F, e X = 0) ∧ ¬Transcendental ℚ (0 : F) ∧
    ¬ ∃ e : T →+* F, e (rationalInc X) = 0

theorem near : Near := by
  refine ⟨⟨(aeval (R := ℚ) (0 : F)).toRingHom,aeval_X _⟩,
    fun tr => tr isAlgebraic_zero,?_⟩
  rintro ⟨e,h⟩
  exact (map_ne_zero e).mpr (RatFunc.algebraMap_ne_zero X_ne_zero) h

/-- A single closed index and its residue degree over the SAME T.
The geometric index includes every embedding into the fixed closure. -/
def mass (L : Type) [Field L] [Algebra T L] : ℕ :=
  ∑ _i : Unit, Module.finrank T L

def places (L : Type) [Field L] [Algebra T L] : ℕ :=
  Nat.card (Σ _i : Unit, L →ₐ[T] AlgebraicClosure T)

theorem indices (L : Type) [Field L] [Algebra T L] [Module.Finite T L] :
    places L = mass L ∧ mass L = Module.finrank T L := by
  have eq : Nat.card (L →ₐ[T] AlgebraicClosure T) = Module.finrank T L :=
    Nat.card_eq_fintype_card.trans (AlgHom.card T L (AlgebraicClosure T))
  let b : (Σ _i : Unit, L →ₐ[T] AlgebraicClosure T) ≃ (L →ₐ[T] AlgebraicClosure T) :=
    ⟨fun a => a.2,fun e => ⟨(),e⟩,fun ⟨(),_⟩ => rfl,fun _ => rfl⟩
  have m : mass L = Module.finrank T L := by simp [mass]
  exact ⟨(Nat.card_congr b).trans (eq.trans m.symm),m⟩

def quad : T[X] := X^2 + C (-rationalInc X)

theorem quadratic : Irreducible quad ∧ quad.natDegree = 2 := by
  have d : quad.natDegree = 2 := by rw [quad,natDegree_X_pow_add_C]
  refine ⟨irreducible_of_degree_le_three_of_not_isRoot (by rw [d]; decide) ?_,d⟩
  intro u h
  have e : u^2 = rationalInc X := by
    simpa [IsRoot,quad,← sub_eq_add_neg,sub_eq_zero] using h
  have ne : rationalInc X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have nu : u ≠ 0 := fun z => ne (by rw [← e,z]; simp)
  have odd : (rationalInc X).intDegree = 1 := RatFunc.intDegree_X
  rw [← e,pow_two,RatFunc.intDegree_mul nu nu] at odd
  omega

local instance : Fact (Irreducible quad) := ⟨quadratic.1⟩

def Single : Prop :=
  mass T = 1 ∧ places T = 1 ∧ 2*0 + 1 + places T = 2 ∧ 0 < places T

theorem single : Single := by
  obtain ⟨a,b⟩ := indices T
  rw [Module.finrank_self] at b
  unfold Single
  omega

def Double : Prop :=
  Nat.card Unit = 1 ∧ mass (AdjoinRoot quad) = 2 ∧ places (AdjoinRoot quad) = 2 ∧
    2*0 + 0 + places (AdjoinRoot quad) = 2 ∧ 0 < places (AdjoinRoot quad) ∧
    ¬ (2*0 + 1 + places (AdjoinRoot quad) = 2) ∧ places (AdjoinRoot quad) ≠ 1

theorem double : Double := by
  let pb := AdjoinRoot.powerBasis quadratic.1.ne_zero
  let : Module.Finite T (AdjoinRoot quad) := Module.Finite.of_basis pb.basis
  obtain ⟨a,b⟩ := indices (AdjoinRoot quad)
  rw [pb.finrank,AdjoinRoot.powerBasis_dim,quadratic.2] at b
  unfold Double
  refine ⟨by simp,?_⟩
  omega

end R27Connected71.Lock
end
