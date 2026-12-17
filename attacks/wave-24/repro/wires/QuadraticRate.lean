import WalshDescent
import Seed
import Proof

namespace CWDescent
noncomputable section
open Frozen

universe u
variable (K : Type u) [Field K]

abbrev Gaussian := QuadraticAlgebra K (-1) 0

theorem generator_square : (QuadraticAlgebra.omega : Gaussian K) ^ 2 = -1 := by
  rw [sq]
  ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem pair_degree : Module.finrank K (Gaussian K) = 2 := by
  rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis (-1 : K) 0), Fintype.card_fin]

theorem pair_weight [Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r)] (a c r s : Bit) :
    weight (L := Gaussian K) (QuadraticAlgebra.basis (-1 : K) 0) a c r s =
      ((QuadraticAlgebra.omega : Gaussian K) ^ (a.val + c.val + r.val + s.val)).re := by
  have h (t : Bit) : QuadraticAlgebra.basis (-1 : K) 0 t =
      (QuadraticAlgebra.omega : Gaussian K) ^ t.val := by
    fin_cases t <;> simp [QuadraticAlgebra.basis_apply_one, QuadraticAlgebra.basis_apply_zero]
  simp only [weight, Module.Basis.coord_apply, QuadraticAlgebra.basis_repr_apply,
    h, pow_add]
  rfl

variable [CharZero K]

theorem nonsplit (hn : ¬ ∃ i : K, i ^ 2 = -1) :
    ∃ (_ : Field (Gaussian K)), Realizes (Gaussian K) 4 10 7 ∧ PaidDescent K (Gaussian K) := by
  let _ : Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r) := ⟨by
    intro r h
    exact hn ⟨r, by simpa using h⟩⟩
  let _ : NeZero (4 : K) := ⟨by norm_num⟩
  exact ⟨inferInstance, CWSeed.seed _ (generator_square K),
    paid (QuadraticAlgebra.basis (-1 : K) 0) (QuadraticAlgebra.basis_apply_zero _ _)⟩

theorem family : Family K := by
  by_cases h : ∃ i : K, i ^ 2 = -1
  · obtain ⟨i, hi⟩ := h
    exact familyInSeedField (CWSeed.seed i hi)
  · obtain ⟨inst, seed, descent⟩ := nonsplit K h
    exact supplyFromSeed seed descent

theorem field_rate :
    IsLUB (Scores K) (rate K) ∧ 0 < rate K ∧ rate K ≤ 1 ∧
    logTwo 70 / 8 ≤ rate K ∧ 7661 / 10000 < logTwo 70 / 8 ∧ (3 : ℝ) / 4 < 7661 / 10000 :=
  ⟨rateIsLUB K, ratePositive K, (rateIsLUB K).2 (unitUpper K),
    frozenCore (rate K) (supplierBound (family K)), calibrated⟩

theorem numberField_rate (F : Type) [Field F] [nf : NumberField F] :
    IsLUB (Scores F) (rate F) ∧ 0 < rate F ∧ rate F ≤ 1 ∧
    logTwo 70 / 8 ≤ rate F ∧ 7661 / 10000 < logTwo 70 / 8 ∧ (3 : ℝ) / 4 < 7661 / 10000 :=
  @Frozen.adapter frozenCore F _ nf (family F)

theorem rational_rate :
    IsLUB (Scores ℚ) (rate ℚ) ∧ 0 < rate ℚ ∧ rate ℚ ≤ 1 ∧
    logTwo 70 / 8 ≤ rate ℚ ∧ 7661 / 10000 < logTwo 70 / 8 ∧ (3 : ℝ) / 4 < 7661 / 10000 :=
  @numberField_rate ℚ _ (inferInstance : NumberField ℚ)

end
end CWDescent
