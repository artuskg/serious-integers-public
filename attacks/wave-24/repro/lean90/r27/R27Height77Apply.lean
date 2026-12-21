import R27Height77

/-! The two requested consumers and the one-input specializations.
The construction of the covers does not pass through the no-section argument. -/
namespace R27Height77Apply
open Row27 R27Height77Freeze
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8500

theorem locked : Target := R27Height77.frozen

theorem withCovers : CoverArithmetic → TVOne → PolynomialValues.Statement :=
  consumer locked

theorem withCapture : CoverArithmetic → Capture → PolynomialValues.Statement :=
  captured locked

theorem arithmetic : PencilArithmetic ∧ CoverArithmetic :=
  ⟨R27Height77.pencils,coversOf locked⟩

theorem originalFrontier (c : CoverArithmetic) (v : TVOne) :
    R27Sector66.Frontier R27Tails67.tails67 :=
  R27Height77.frontier c v R27Tails67.tails67

theorem originalGeometry (c : CoverArithmetic) (v : TVOne) :
    R27Composed67.GeometricInput R27Composed67.tails67 :=
  R27Height77.geometricInput c v R27Composed67.tails67

theorem originalExceptional : CoverArithmetic → TVOne → R27Exclude73Freeze.Exceptional :=
  R27Height77.exceptional

theorem originalTests (c : CoverArithmetic) (v : TVOne) : Degree70Apply.Tests :=
  R27Exclude73Apply.exactTests.mp (originalExceptional c v)

theorem direct : TVOne → PolynomialValues.Statement :=
  oneInput locked

theorem fromCapture : Capture → PolynomialValues.Statement :=
  withCapture R27Height77.covers

theorem fromSpec (spec : TVSpec) : PolynomialValues.Statement :=
  direct (R27Height77.specialize spec)

theorem exclusions (v : TVOne) : SectorResults :=
  R27Height77.sectors R27Height77.covers v

theorem strongest : Grid → PolynomialValues.Statement ∧ SectorResults :=
  geometric locked

/-- Two inherited routes at their literal signatures, for comparison only. -/
theorem inheritedAtSpec (v : TVSpec) : PolynomialValues.Statement ∧ PolynomialValues.Statement :=
  ⟨Row27.fromSpec v R27Height77.pencils R27Height77.covers,
    R27LogBound73Apply.application (originalGeometry R27Height77.covers (fixedTV v))
      v R27Height77.planes⟩

end R27Height77Apply
