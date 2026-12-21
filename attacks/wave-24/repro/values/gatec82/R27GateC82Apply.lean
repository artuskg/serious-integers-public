import R27GateC82Bind

theorem heightFew82 : PolynomialValues.FewValues :=
  viaHeight82.1

theorem heightDegree82 : PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo :=
  viaHeight82.2.1

theorem heightPacking82 : PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking :=
  viaHeight82.2.2

theorem fibreFew82 : PolynomialValues.FewValues :=
  viaFibre82.1

theorem fibreDegree82 : PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo :=
  viaFibre82.2.1

theorem fibrePacking82 : PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking :=
  viaFibre82.2.2


set_option pp.all true
set_option pp.maxSteps 10000000
set_option pp.deepTerms true
#print heightFew82
#print axioms heightFew82
#print heightDegree82
#print axioms heightDegree82
#print heightPacking82
#print axioms heightPacking82
#print fibreFew82
#print axioms fibreFew82
#print fibreDegree82
#print axioms fibreDegree82
#print fibrePacking82
#print axioms fibrePacking82
