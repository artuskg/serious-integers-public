import R27Rigid73

namespace R27Rigid73Apply
open Row27 R27Sector66 R27Tails67

theorem rigidOnly : R27Reached71.Only (@R27Maps70.Factor) := R27Rigid73.rigid

theorem frozen : R27Rigid73Freeze.Target := rigidOnly

theorem escape : Escape R27Tails67.tails67 :=
  R27Rigid73Freeze.consume frozen

theorem strongest (tv : TVSpec) (sec : Frontier R27Tails67.tails67) :
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement :=
  R27Rigid73Freeze.strongest frozen tv sec

end R27Rigid73Apply
