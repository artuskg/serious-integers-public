import BridgeColdPriceLiouvilleApply

open ArithmeticProofFramework
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Layout)
open OAI.NumberTheory.ABC.HeightPrice (Menu)
open Finset
namespace ColdToLiouville

/-- Unpack both the layout and the quantitative claim in an independent consumer type. -/
theorem audited (P : ColdPrice ℚ) (h : Menu P) :
    ∃ C : LiouvilleFlatCertificate, C.K = {C.F} ∧
      (∀ x, C.F.val x = P.real (Layout.pi (fun v => Layout.atom (x.y v) (x.X v))) x.T) ∧
      (∀ (x : LabelledTensor EuclideanPlane) (N s H : ℝ) (S : Finset ℕ),
        Integral x.T → x.T ≠ 0 → 1 ≤ N → x.SupportBoxLogCardLE N →
        (∀ p ∈ S, Nat.Prime p) → C.F.HasSAdicApproximations x S s H (4 * N) →
        C.F.val x ≤ max s 0) ∧
      (∀ (L : List (LabelledTensor EuclideanPlane)) (δ κ : ℝ),
        (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ →
        ∀ (x : LabelledTensor EuclideanPlane) (N v s H : ℝ) (S : Finset ℕ),
          Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
          x.SupportBoxLogCardLE N → (∀ p ∈ S, Nat.Prime p) →
          (∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → v ≤ G.val x) →
          C.F.HasSAdicApproximations x S s H (4 * N) → v - κ * N ≤ max s 0) :=
  bridge P h

/-- Exercise the same law on the same witness, including the excluded slope. -/
theorem live_controls : ∃ P : ColdPrice ℚ, Menu P ∧
    ∃ C : LiouvilleFlatCertificate, Result P C ∧
      C.F.HasSAdicApproximations scalar {2} 0 0 (4 * 1) ∧
      (¬ C.F.HasSAdicApproximations scalar {2} (-1) 0 (4 * 1)) ∧
      (¬ ∀ x, C.F.val x = 0) ∧ C.F.val scalar ≤ max 0 0 := by
  obtain ⟨P, hm, C, hr⟩ := realized
  obtain ⟨hi, hn, _, hN, ha, hp, _, hs⟩ := full_test C.F
  exact ⟨P, hm, C, hr, hs, scalar_excluded _, zero_excluded _,
    hr.2.2.1 scalar 1 0 0 {2} hi hn hN ha hp hs⟩

theorem checked_application (P : ColdPrice ℚ) (hm : Menu P) : Nonempty BinaryGaussianModel := by
  obtain ⟨C, _, _, _, h⟩ := audited P hm
  exact FlatRealization.nonempty_binaryGaussianModel_of_liouvilleFlat (replaceLaw C h)

end ColdToLiouville
