import R27Intersection68Freeze
import R27Intersection68
import R27Intersection68Controls

/- Candidate for a fresh replay with the archived, unaltered controls. -/
set_option autoImplicit false
noncomputable section
open R27Canonical64 R27Intersection68
open Intersection68Freeze

namespace R27Intersection68Driver

theorem legal : Intersection68Freeze.Legal :=
  R27Intersection68Controls.legal

theorem near : Intersection68Freeze.Near :=
  R27Intersection68Controls.near

theorem orders : Intersection68Freeze.Orders :=
  @R27Intersection68.simultaneous

theorem test : Intersection68Freeze.LocalTest :=
  @R27Intersection68.localLength

theorem moving (tails : Tails) (w : NumericalWork tails) :
    Intersection68Freeze.Moving tails :=
  R27Intersection68.moving tails w

theorem target (tails : Tails) (w : NumericalWork tails) (post : ConnectedWork tails) :
    Intersection68Freeze.Target tails :=
  R27Intersection68.incidenceWork tails w post

theorem bridge : Intersection68Freeze.Bridge := R27Intersection68.bridge
theorem consumer : Intersection68Freeze.Consumer := R27Intersection68.consumer
theorem selected : Intersection68Freeze.Selected := R27Intersection68.selected

theorem useSelected (w : NumericalWork R27Transverse67.tails67)
    (post : ConnectedWork R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  selected (target R27Transverse67.tails67 w post) payment tv planes

#check (legal : Intersection68Freeze.Legal)
#check (near : Intersection68Freeze.Near)
#check (orders : Intersection68Freeze.Orders)
#check (test : Intersection68Freeze.LocalTest)
#check (moving : ∀ t : Tails, NumericalWork t → Intersection68Freeze.Moving t)
#check (target : ∀ t : Tails, NumericalWork t → ConnectedWork t → Intersection68Freeze.Target t)
#check (bridge : Intersection68Freeze.Bridge)
#check (consumer : Intersection68Freeze.Consumer)
#check (selected : Intersection68Freeze.Selected)
#check R27Intersection68Controls.nonvacuous
#check R27Intersection68Controls.tangent
#print axioms legal
#print axioms near
#print axioms useSelected

end R27Intersection68Driver
end
