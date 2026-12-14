import DirectArrow_Tier1_SkolemPositivity_Row31_v2
import row31_phasetests.Dispatch
import row31_phasetests.Cells
import row31_phasetests.Kernel
import row31_phasetests.Reflection
import row31_phasetests.DecisionCode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1000

/-! Closed phase tests for the original evaluator. The earlier conditional
reductions remain available. The chart construction is a separate premise. -/
namespace Row31

open Phase

theorem phaseTests_of_QE (kernels : Hermite.Sym.KernelSpec)
    (reflection : Encode.Reflection) (computes : Computable₂ Encode.run) : PhaseTests := by
  have ht := Encode.run_correct (Hermite.Sym.cells_of_kernels kernels) reflection
  exact ⟨program ht,program_comp computes ht,program_spec ht⟩

theorem fromChartsAndQE (charts : ArithmeticCharts) (kernels : Hermite.Sym.KernelSpec)
    (reflection : Encode.Reflection) (computes : Computable₂ Encode.run) :
    SkolemPositivity.Statement :=
  fromTrusted charts (phaseTests_of_QE kernels reflection computes)

theorem run_correct : Correct Encode.run :=
  Encode.run_correct (Hermite.Sym.cells_of_kernels Hermite.Sym.kernels_proved) Encode.reflection_proved

theorem phaseTests_proved : PhaseTests :=
  phaseTests_of_QE Hermite.Sym.kernels_proved Encode.reflection_proved Encode.run_computable

theorem fromChartsOnly : ArithmeticCharts → SkolemPositivity.Statement :=
  fun charts => fromTrusted charts phaseTests_proved

end Row31

#print axioms Row31.phaseTests_of_QE
#print axioms Row31.fromChartsAndQE
#print axioms Row31.Hermite.Sym.kernels_proved
#print axioms Row31.Phase.Encode.reflection_proved
#print axioms Row31.run_correct
#print axioms Row31.Phase.Encode.run_computable
#print axioms Row31.phaseTests_proved
#print axioms Row31.fromChartsOnly
