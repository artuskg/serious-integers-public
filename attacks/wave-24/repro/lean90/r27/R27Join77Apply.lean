import R27Join77

namespace R27Join77Apply
open R27Composed67 R27Exclude73Freeze R27Sector66 R27Join77
set_option maxHeartbeats 6000000
set_option maxRecDepth 8500

/-- The frozen consumer now has its complete joint argument. -/
theorem original (ex : Exceptional) (tv : Row27.TVSpec) : PolynomialValues.Statement :=
  R27Join77Freeze.consumer joint ex tv

theorem geometric (pay : GeometricInput tails67) (tv : Row27.TVSpec) :
    PolynomialValues.Statement :=
  R27Join77Freeze.geometricConsumer joint pay tv

/-- The earlier consumers at their actual arities. -/
theorem viaExclude (ex : Exceptional) (tv : Row27.TVSpec) : PolynomialValues.Statement :=
  R27Exclude73Apply.strongest ex transverse tv planes

theorem rigidResult (ex : Exceptional) (tv : Row27.TVSpec) :
    R27Tails67.Escape tails67 ∧ R27Tails67.Degrees tails67 ∧ PolynomialValues.Statement :=
  R27Rigid73Apply.strongest tv (toFrontier (payment ex))

theorem viaRigid (ex : Exceptional) (tv : Row27.TVSpec) : PolynomialValues.Statement :=
  (R27Rigid73Apply.strongest tv (toFrontier (payment ex))).2.2

theorem viaSector (ex : Exceptional) (tv : Row27.TVSpec) : PolynomialValues.Statement :=
  R27Real66.finalApplication tv tails67
    (sectorFromFrontier tails67 (exceptionalIffFrontier.mp ex)) planes

theorem viaLog (pay : GeometricInput tails67) (tv : Row27.TVSpec) :
    PolynomialValues.Statement :=
  R27LogBound73Apply.application pay tv planes

end R27Join77Apply
