import R09Field85

open scoped NumberField
open NumberField R09Trace80
namespace R09Field85

theorem normPairing (F : Type) [Field F] [NumberField F] (σ : F)
    (hs : FiniteUnramified σ) : IsSquare (Algebra.norm ℚ σ) :=
  (viaPairing F σ hs).1

theorem normBlij (F : Type) [Field F] [NumberField F] (σ : F)
    (hs : FiniteUnramified σ) : IsSquare (Algebra.norm ℚ σ) :=
  (viaBlij F σ hs).1

theorem atPairing (F : Type) [Field F] [NumberField F] (σ β : F) (I : FI F)
    (hs : FiniteUnramified σ) (hb : β ≠ 0) (hi : principal β * delta F = I ^ 2) :
    IsSquare (Algebra.norm ℚ σ) ∧
    8 ∣ sig (negatives (β * σ)) - sig (negatives β) ∧
    4 ∣ negativeSum (negatives β) (negatives σ) :=
  ⟨(viaPairing F σ hs).1, ((viaPairing F σ hs).2 β I hb hi).1,
    ((viaPairing F σ hs).2 β I hb hi).2⟩

theorem atBlij (F : Type) [Field F] [NumberField F] (σ β : F) (I : FI F)
    (hs : FiniteUnramified σ) (hb : β ≠ 0) (hi : principal β * delta F = I ^ 2) :
    IsSquare (Algebra.norm ℚ σ) ∧
    8 ∣ sig (negatives (β * σ)) - sig (negatives β) ∧
    4 ∣ negativeSum (negatives β) (negatives σ) :=
  ⟨(viaBlij F σ hs).1, ((viaBlij F σ hs).2 β I hb hi).1,
    ((viaBlij F σ hs).2 β I hb hi).2⟩

theorem guarded (F : Type) [Field F] [NumberField F] (σ β : F) (I : FI F)
    (hs : FiniteUnramified σ) (hb : β ≠ 0) (hi : principal β * delta F = I ^ 2)
    (hz : sig (negatives β) = 0) (h4 : |sig (negatives (β * σ))| ≤ 4) :
    sig (negatives (β * σ)) = 0 :=
  balanced F σ β I hs hb hi hz h4

theorem atDegree (F : Type) [Field F] [NumberField F] (hF : Module.finrank ℚ F ≤ 4)
    (σ β : F) (I : FI F) (hs : FiniteUnramified σ) (hb : β ≠ 0)
    (hi : principal β * delta F = I ^ 2) (hz : sig (negatives β) = 0) :
    IsSquare (Algebra.norm ℚ σ) ∧ sig (negatives (β * σ)) = 0 ∧
    4 ∣ negativeSum (negatives β) (negatives σ) :=
  ⟨normBlij F σ hs, degreeFour F hF σ β I hs hb hi hz, (atBlij F σ β I hs hb hi).2.2⟩

theorem atUnit :
    IsSquare (Algebra.norm ℚ (1 : ℚ)) ∧
    8 ∣ sig (negatives ((1 : ℚ) * 1)) - sig (negatives (1 : ℚ)) ∧
    4 ∣ negativeSum (negatives (1 : ℚ)) (negatives (1 : ℚ)) :=
  atPairing ℚ 1 1 1 splitOne.1 unitInput.1 unitInput.2.2

end R09Field85

set_option pp.explicit true
set_option pp.universes true
set_option pp.proofs true
set_option pp.maxSteps 1000000
#check @R09Field85.normPairing
#print R09Field85.normPairing
#print axioms R09Field85.normPairing
#check @R09Field85.normBlij
#print R09Field85.normBlij
#print axioms R09Field85.normBlij
#check @R09Field85.atPairing
#print R09Field85.atPairing
#print axioms R09Field85.atPairing
#check @R09Field85.atBlij
#print R09Field85.atBlij
#print axioms R09Field85.atBlij
#check @R09Field85.guarded
#print R09Field85.guarded
#print axioms R09Field85.guarded
#check @R09Field85.atDegree
#print R09Field85.atDegree
#print axioms R09Field85.atDegree
#check @R09Field85.atUnit
#print R09Field85.atUnit
#print axioms R09Field85.atUnit
