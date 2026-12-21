import R27Metrics84

/-! Applied reduction. The same pair is used for every positive index.
The remaining local and arithmetic obligations are kept explicit. -/
namespace R27Metrics84Apply
open R27Metrics84Freeze
open R27Height77Freeze (Grid)

theorem locked : Target := R27Metrics84.frozen

theorem exactRival : Reduced ↔ Geometry ∧ Grid := rival locked

theorem underGeometry (g : Geometry) : Reduced ↔ Grid :=
  exactRival.trans (and_iff_right g)

theorem grid : Reduced → Grid := toGrid locked

theorem tv : Reduced → Row27.TVOne := toTV locked

theorem direct : Reduced → PolynomialValues.Statement := consumer locked

end R27Metrics84Apply
