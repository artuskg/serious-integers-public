import R27GateC82Freeze
import OAI.NumberTheory.Vojta.Main

theorem exactComparator82 : OAI.NumberTheory.Vojta.comparator82 :=
  @OAI.NumberTheory.Vojta.truncated_height_inequality

theorem exactCommon82 : OAI.NumberTheory.Vojta.TruncatedHeightInequality :=
  @OAI.NumberTheory.Vojta.truncated_height_inequality

theorem bound82 : Row27.TVSpec :=
  @OAI.NumberTheory.Vojta.truncated_height_inequality

theorem viaHeight82 : PolynomialValues.Statement :=
  R27Height77Apply.direct (Row27.fixedTV bound82)

theorem viaFibre82 : PolynomialValues.Statement :=
  R27Fibre77Apply.original bound82

set_option pp.all true
set_option pp.maxSteps 10000000
set_option pp.deepTerms true
#print exactComparator82
#print axioms exactComparator82
#print exactCommon82
#print axioms exactCommon82
#print bound82
#print axioms bound82
#print viaHeight82
#print axioms viaHeight82
#print viaFibre82
#print axioms viaFibre82
