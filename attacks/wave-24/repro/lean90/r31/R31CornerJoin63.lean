import R31Dim62
import R31Finsect62
import R31Construct62

noncomputable section
namespace R31Corner63
open OAI.NumberTheory.EffectiveVojta.Solvers

theorem strict : R31Resolve60.Construct → solveSpec → Frozen.Statement :=
  R31Finsect62.strict R31Dim62.dimension

theorem endpoint : R31Resolve60.Construct → solveSpec → SkolemPositivity.Statement :=
  R31Finsect62.endpoint R31Dim62.dimension

theorem reverseStrict : R31Resolve60.Construct → solveSpec → Frozen.Statement :=
  R31Dim62.strict R31Finsect62.finiteSections

theorem reverseEndpoint : R31Resolve60.Construct → solveSpec → SkolemPositivity.Statement :=
  R31Dim62.endpoint R31Finsect62.finiteSections

end R31Corner63
end
