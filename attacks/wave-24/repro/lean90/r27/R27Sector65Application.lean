import R27Sector65
import R27Sector65Controls
noncomputable section
namespace R27Sector65.Driver
open R27Canonical64 R27Terminal63
set_option maxHeartbeats 3000000
theorem levels : Frozen.RationalLevels := fun _ _ _ h arc => primeLevel h arc
theorem noSplit : Frozen.NonSplit := fun _ _ _ h arc => nonSplit h arc
theorem legal : Frozen.Legal := Controls.legal
theorem near : Frozen.Near := Controls.near
theorem inherited : Frozen.Fallback := R27Canonical64.application
theorem goalFrom (geo : ∀ tails : Tails, R27Sector65.Remaining tails) :
    Frozen.Goal := fun tails => R27Sector65.sector tails (geo tails)
theorem consumeFrom (geo : ∀ tails : Tails, R27Sector65.Remaining tails) :
    Frozen.Consumer := fun tv tails => R27Sector65.application tv tails (geo tails)
theorem finalApplication (tv : Row27.TVSpec) (tails : Tails)
    (geo : R27Sector65.Remaining tails)
    (planes : R27Smooth62.PlaneWork target (planeT further (endGoal tails))) :
    PolynomialValues.Statement :=
  R27Canonical64.application tv tails (R27Sector65.sector tails geo) planes
end R27Sector65.Driver
