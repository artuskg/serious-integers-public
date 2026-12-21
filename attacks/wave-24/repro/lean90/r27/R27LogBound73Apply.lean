import R27LogBound73

/-! The selected-stage bound at its inherited type, and the original
consumer with both the log and rank inputs discharged. -/
namespace R27LogBound73Apply

theorem logBound : R27Connected71.LogBound :=
  R27LogBound73.Freeze.exactly.mp R27LogBound73.work

theorem geometry : R27Balance69.Geometry R27Transverse67.tails67 :=
  R27Connected71.geometry logBound

theorem application
    (payment : R27Composed67.GeometricInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  R27LogBound73.Freeze.consume R27LogBound73.work payment tv planes

end R27LogBound73Apply
