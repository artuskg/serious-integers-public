import R09Strip72Freeze
import R09Strip72

namespace R09Strip72

theorem application (μ r : ℝ) (p : Strip μ r) :
    IsGreatest (values μ r) (B μ r (theta0 r) 0) ∧
    Epl μ r = r + r * C ((2 * μ - theta0 r) / (2 * μ + theta0 r)) ∧
    Xi μ r = branches μ r :=
  consumer optimizer μ r p

theorem complete (μ r : ℝ) (p : Strip μ r) :
    Rect μ (theta0 r) 0 ∧
    B μ r (theta0 r) 0 = r + r * C ((2*μ - theta0 r) / (2*μ + theta0 r)) ∧
    (∀ θ t : ℝ, Rect μ θ t → B μ r θ t ≤ B μ r (theta0 r) 0 ∧
      (B μ r θ t = B μ r (theta0 r) 0 ↔ θ = theta0 r ∧ t = 0)) ∧
    IsGreatest (values μ r) (B μ r (theta0 r) 0) ∧
    Epl μ r = r + r * C ((2*μ - theta0 r) / (2*μ + theta0 r)) ∧
    Xi μ r = min (r - nu μ - phi μ)
      (r - nu μ - r * C ((2*μ - theta0 r) / (2*μ + theta0 r))) := by
  obtain ⟨q,e,u⟩ := optimizer μ r p
  exact ⟨q, e, fun θ t a => ⟨u θ t a, equality_iff p a⟩, application μ r p⟩

end R09Strip72
