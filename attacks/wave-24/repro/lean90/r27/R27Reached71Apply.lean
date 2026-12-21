import R27Reached71

namespace R27Reached71Apply
open Row27 R27Sector66 R27Tails67 R27Reached71

/-- The rigid-only premise has exactly the original quantifiers. -/
theorem residual (r : RigidOnly) : R27Maps70.Residual R27Tails67.tails67 :=
  discharge r

theorem maps (r : RigidOnly) : R27Adjoint69Marks.Maps R27Tails67.tails67 :=
  (R27Maps70.equivalent _).mp (residual r)

theorem supply (r : RigidOnly) : R27Growth68.Inputs R27Tails67.tails67 :=
  Maps70Apply.exactSupply (residual r)

theorem escape (r : RigidOnly) : Escape R27Tails67.tails67 :=
  R27Growth68.escape _ (supply r)

theorem strongest (r : RigidOnly) (tv : TVSpec) (sec : Frontier R27Tails67.tails67) :
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement :=
  R27Reached71Freeze.consume (residual r) tv sec

theorem geometric (g : Geometric) (tv : TVSpec) (sec : Frontier R27Tails67.tails67) :
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement :=
  strongest (viaGeometry g) tv sec

end R27Reached71Apply
