import R27Projection71Freeze
import R27Projection71

/-! Applications at the frozen choice, with the two routes kept separate. -/
noncomputable section
open R27Trace70 R27Rank70 R27Projection71
namespace Projection71Apply

theorem realized : Projection71Lock.PlaneWork :=
  selectedPlane R27Transverse67.tails67

theorem selected : RankWork R27Transverse67.tails67 := R27Projection71.rankSelected

theorem integrated : Projection71Lock.Result :=
  Projection71Lock.rankConsumer selected

theorem uniform : Trace70Lock.Uniform R27Transverse67.tails67 := integrated.2.1

theorem indices : Trace70Lock.Target R27Transverse67.tails67 :=
  Trace70Apply.rankTarget _ selected

theorem numerical : R27Intersection68.NumericalWork R27Transverse67.tails67 :=
  R27Balance69.numbers _ indices.2

theorem application
    (g : R27Balance69.Geometry R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  integrated.2.2 g payment tv planes

theorem byNumbers
    (g : R27Intersection68.ConnectedWork R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  R27Intersection68.strongestSelected numerical g payment tv planes

theorem exactProjection (h : Remaining R27Transverse67.tails67) : Projection71Lock.Target :=
  R27Projection71.reduce _ h

theorem projectedRank (h : Remaining R27Transverse67.tails67) :
    RankWork R27Transverse67.tails67 :=
  fromProjection _ (exactProjection h)

theorem exactConsumer (h : Remaining R27Transverse67.tails67) : Projection71Lock.Result :=
  Projection71Lock.consumer (exactProjection h)

theorem primeApplication (h : Remaining R27Transverse67.tails67)
    (g : R27Balance69.Geometry R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  (exactConsumer h).2.2 g payment tv planes

end Projection71Apply
end
