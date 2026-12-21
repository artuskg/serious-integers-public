import BridgeColdPriceLiouvilleBridge
import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.ExistsPrimeFunctionalsOfFlatRealization

open ArithmeticProofFramework
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC.HeightPrice (Menu)
namespace ColdToLiouville

/-- Unchanged project-11 consumer. -/
theorem consumer : LiouvilleFlatCertificate → HasBinaryGaussianModel :=
  FlatRealization.nonempty_binaryGaussianModel_of_liouvilleFlat

theorem model_of_menu (P : ColdPrice ℚ) (hm : Menu P) : HasBinaryGaussianModel :=
  applyTo consumer bridge P hm

/-- Existence is used only for this specialization and its corollary. -/
theorem realized : ∃ P : ColdPrice ℚ, Menu P ∧
    ∃ C : LiouvilleFlatCertificate, Result P C := by
  obtain ⟨P, hm⟩ := satisfier
  exact ⟨P, hm, bridge P hm⟩

theorem model : HasBinaryGaussianModel := by
  obtain ⟨P, hm⟩ := satisfier
  exact model_of_menu P hm

end ColdToLiouville
