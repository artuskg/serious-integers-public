import R27Connected71Apply
import R27Projection71Apply

/-! Turn 73. The target and the selected-rank consumer are fixed before
the construction. The controls exercise components of the target. -/
noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open R27Balance69 R27Connected71
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

namespace R27LogBound73.Freeze

def Target : Prop :=
  R27Transverse67.Work R27Transverse67.tails67 fun _ _ _ Y P =>
    ¬Composed Y → RigidPole Y → ¬Y.big →
      ∀ (p : R27Transverse67.Pair Y) (h : Numerical p),
        (∀ x, PrincipalPair p (realized p h).frame x) →
          ∀ stage : Nonempty (Stage p P h),
            UnitsOnLeaf p h (Classical.choice stage).d →
            Lower (Classical.choice stage).d h (Classical.choice stage).ep

theorem exactly : Target ↔ R27Connected71.LogBound := Iff.rfl

theorem consume (work : Target)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  R27Connected71.application work Projection71Apply.selected payment tv planes

local notation "Ω" => AlgebraicClosure T

/-- Projection off evaluation at false on the full two-point space. -/
def two : Action Bool where
  V := ⊤
  finite := by infer_instance
  separates := by
    intro x y h
    let v : (⊤ : Submodule Ω (Bool → Ω)) := ⟨fun i => if i then 1 else 0,trivial⟩
    have e := h v
    cases x <;> cases y
    · rfl
    · exact (zero_ne_one (show (0 : Ω) = 1 from e)).elim
    · exact (one_ne_zero (show (1 : Ω) = 0 from e)).elim
    · rfl
  D := {
    toFun := fun w => ⟨fun i => w.val i - w.val false,trivial⟩
    map_add' := by
      intro v w
      apply Subtype.ext
      funext i
      change v.val i + w.val i - (v.val false + w.val false) =
        v.val i - v.val false + (w.val i - w.val false)
      ring
    map_smul' := by
      intro c w
      apply Subtype.ext
      funext i
      change c * w.val i - c * w.val false = c * (w.val i - w.val false)
      exact (mul_sub _ _ _).symm }
  constants := by
    intro w h x y
    have k (i : Bool) : w.val i = w.val false :=
      sub_eq_zero.mp (congrFun (congrArg Subtype.val h) i)
    exact (k x).trans (k y).symm

theorem legal : ∃ A : Action Bool,
    (∀ w, (A.D w).val false = 0) ∧
    ∃ w : A.V, w.val false ≠ w.val true ∧ (A.D w).val true = 1 := by
  refine ⟨two,fun w => sub_self _,⟨fun i => if i then 1 else 0,trivial⟩,?_,?_⟩
  · exact zero_ne_one
  exact sub_zero _

/-- Forgetting the kernel condition accepts the zero endomorphism of
the same separating space. The genuine interface rules out both zeros. -/
theorem near :
    ((∀ w : two.V, ((0 : Module.End Ω two.V) w).val false = 0 ∧
      ((0 : Module.End Ω two.V) w).val true = 0) ∧
      ∃ w : two.V, (0 : Module.End Ω two.V) w = 0 ∧ w.val false ≠ w.val true) ∧
    ¬ ∃ A : Action Bool, (∀ w, (A.D w).val false = 0) ∧ (∀ w, (A.D w).val true = 0) := by
  refine ⟨⟨fun _ => ⟨rfl,rfl⟩,⟨fun i => if i then 1 else 0,trivial⟩,rfl,zero_ne_one⟩,?_⟩
  rintro ⟨A,h,k⟩
  exact Bool.false_ne_true (actionUnique A false true h k)

theorem boundaryZero : ∃ A : Action Unit,
    Module.finrank Ω A.V = 0 ∧ ∀ w, (A.D w).val () = 0 := by
  let A : Action Unit := {
    V := ⊥
    finite := by infer_instance
    separates := fun _ _ _ => Subsingleton.elim _ _
    D := 0
    constants := fun _ _ x y => congrArg _ (Subsingleton.elim x y) }
  exact ⟨A,by change Module.finrank Ω (⊥ : Submodule Ω (Unit → Ω)) = 0; simp,fun _ => rfl⟩

local instance : Fact (Irreducible Lock.quad) := ⟨Lock.quadratic.1⟩

/-- One closed index of degree two already accounts for two geometric
evaluations. It cannot share a killed open with itself across embeddings. -/
theorem weightTwo :
    Nat.card Unit = 1 ∧ Lock.mass (AdjoinRoot Lock.quad) = 2 ∧
    Lock.places (AdjoinRoot Lock.quad) = 2 ∧
    2 < 1 + Lock.places (AdjoinRoot Lock.quad) ∧
    ¬ ∃ A : Action (Σ _i : Unit, AdjoinRoot Lock.quad →ₐ[T] Ω),
        ∀ x w, (A.D w).val x = 0 := by
  obtain ⟨a,b,c,_⟩ := Lock.double
  refine ⟨a,b,c,by omega,?_⟩
  rintro ⟨A,k⟩
  have sub : Subsingleton (Σ _i : Unit, AdjoinRoot Lock.quad →ₐ[T] Ω) :=
    ⟨fun x y => actionUnique A x y (k x) (k y)⟩
  let J := Σ _i : Unit, AdjoinRoot Lock.quad →ₐ[T] Ω
  change Nat.card J = 2 at c
  obtain ⟨u⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card J by omega)).1
  have eq : Nat.card J = 1 := Nat.card_eq_one_iff_exists.mpr ⟨u,fun v => sub.elim v u⟩
  omega

end R27LogBound73.Freeze
end
