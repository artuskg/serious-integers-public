import R09Trace80Apply

open scoped NumberField nonZeroDivisors BigOperators Matrix
open NumberField R09Trace80

namespace R09Pairing83

/- The order notation uses scoped NumberField. Bit and Oct are the inherited
   ZMod abbreviations. The integer cast to Bit uses the ordinary Int.cast.
   The multiplication in the dyadic equality is in F. No extra instances. -/
def PairingTrace : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : 𝓞 F →+ ℤ),
    Decomposition.Perfect t →
    ∃ w : 𝓞 F,
      (∀ x, parity (t (x^2) : Oct) = parity (t (x*w) : Oct)) ∧
      ∀ k : 𝓞 F, parity (t (k*w^2) : Oct) =
        ((Algebra.trace ℤ (𝓞 F) k : ℤ) : Bit)

def DyadicPair : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FI F), I ≠ 0 →
    ∃ a ∈ I⁻¹, ∃ b ∈ I, ∃ u : 𝓞 F, a*b = 1+2*algebraMap (𝓞 F) F u

def NormParity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : 𝓞 F),
    IsSquare (Algebra.norm ℚ (algebraMap (𝓞 F) F (1+4*k))) →
    ((Algebra.trace ℤ (𝓞 F) k : ℤ) : Bit) = 0

def Composition : Prop :=
  DyadicPair → NormParity → PairingTrace → VanDerBlij → FieldGoal

def Delivery : Prop := DyadicPair → NormParity → VanDerBlij → FieldGoal

def Balanced : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ β : F) (I : FI F),
    FiniteUnramified σ → β ≠ 0 → principal β * delta F = I^2 →
    sig (negatives β) = 0 → |sig (negatives (β*σ))| ≤ 4 →
    sig (negatives (β*σ)) = 0

theorem consume (p : PairingTrace) (c : Composition) : Delivery :=
  fun d n v => c d n p v

theorem balancedOfField (h : FieldGoal) : Balanced := by
  intro F _ _ σ β I hs hb hi hz h4
  have hd := ((h F σ hs).2 β I hb hi).1
  rw [abs_le] at h4
  omega

theorem consumeBalanced (p : PairingTrace) (c : Composition)
    (d : DyadicPair) (n : NormParity) (v : VanDerBlij) : Balanced :=
  balancedOfField (consume p c d n v)

/-- Same perfect t, same k, same characteristic element. The rival asks
only for one correction, conditional on the rational norm square. -/
def SingleCorrection : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : 𝓞 F →+ ℤ),
    Decomposition.Perfect t → ∀ k : 𝓞 F,
    IsSquare (Algebra.norm ℚ (algebraMap (𝓞 F) F (1+4*k))) →
    ∃ w : 𝓞 F, (∀ x, parity (t (x^2) : Oct) = parity (t (x*w) : Oct)) ∧
      parity (t (k*w^2) : Oct) = 0

theorem compareSingle (p : PairingTrace) (n : NormParity) : SingleCorrection := by
  intro F _ _ t ht k hk
  obtain ⟨w,hw,hwk⟩ := p F t ht
  exact ⟨w,hw,(hwk k).trans (n F k hk)⟩

/-- Even the rival's freedom to pick a fresh characteristic witness at k
    does not change the measured bit. This comparison uses the signed law
    as a parameter and has no existence claim for an arithmetic input. -/
theorem sameCorrection (p : PairingTrace) (F : Type) [Field F] [NumberField F]
    (t : 𝓞 F →+ ℤ) (ht : Decomposition.Perfect t) (k u : 𝓞 F)
    (hu : ∀ x, parity (t (x^2) : Oct) = parity (t (x*u) : Oct)) :
    parity (t (k*u^2) : Oct) = ((Algebra.trace ℤ (𝓞 F) k : ℤ) : Bit) := by
  obtain ⟨w,hw,hk⟩ := p F t ht
  rw [← hk k]
  have e := (hu (k*(u+w))).symm.trans (hw (k*(u+w)))
  have a : k*(u+w)*u = k*u^2 + k*u*w := by ring
  have b : k*(u+w)*w = k*w^2 + k*u*w := by ring
  rw [a,b,map_add,map_add,Int.cast_add,Int.cast_add,map_add,map_add] at e
  exact add_right_cancel e

theorem singleIff (p : PairingTrace) (F : Type) [Field F] [NumberField F]
    (t : 𝓞 F →+ ℤ) (ht : Decomposition.Perfect t) (k : 𝓞 F) :
    (∃ w : 𝓞 F, (∀ x, parity (t (x^2) : Oct) = parity (t (x*w) : Oct)) ∧
      parity (t (k*w^2) : Oct) = 0) ↔ ((Algebra.trace ℤ (𝓞 F) k : ℤ) : Bit) = 0 := by
  constructor
  · rintro ⟨u,hu,h⟩
    exact (sameCorrection p F t ht k u hu).symm.trans h
  · intro h
    obtain ⟨w,hw,hk⟩ := p F t ht
    exact ⟨w,hw,(hk k).trans h⟩

/- Controls are finite coordinate algebras only. No arithmetic realization
   by a number field, ideal or self-dual lattice is asserted. -/
namespace Controls

abbrev V := Bit × Bit
abbrev M := Matrix (Fin 2) (Fin 2) Bit
def act (m : M) (x : V) : V :=
  (m 0 0*x.1 + m 0 1*x.2, m 1 0*x.1 + m 1 1*x.2)
def tr (m : M) : Bit := m 0 0 + m 1 1

theorem actualTrace (m : M) : tr m = Matrix.trace m := by
  simp [Matrix.trace, Fin.sum_univ_two, tr]

def splitM (k : V) : M := !![k.1,0; 0,k.2]
def total (x : V) : Bit := x.1+x.2
def unit : V := (1,1)
def leftBit (k : V) : Bit := (k*unit^2).1
def rightBit (k : V) : Bit := (k*unit^2).2

set_option maxHeartbeats 1200000 in
theorem splitLaw :
    (∀ k x, act (splitM k) x = k*x) ∧
    (∀ x, (∀ y, total (x*y) = 0) → x = 0) ∧
    (∀ x, total (x^2) = total (x*unit)) ∧
    (∀ k, total (k*unit^2) = tr (splitM k)) ∧
    total ((1,0)*unit^2) = 1 ∧ tr (splitM (1,0)) = 1 ∧
    total ((1,1)*unit^2) = 0 ∧ tr (splitM (1,1)) = 0 := by decide

theorem cancellation :
    leftBit (1,1) ≠ 0 ∧ rightBit (1,1) ≠ 0 ∧
    leftBit (1,1) + rightBit (1,1) = 0 ∧
    leftBit (1,0) + rightBit (1,0) ≠ 0 ∧
    (∀ k, total (k*unit^2) = 0 ↔ leftBit k + rightBit k = 0) ∧
    ¬ (∀ k, total (k*unit^2) = 0 → leftBit k = 0 ∧ rightBit k = 0) := by decide

def jet (x y : V) : V := (x.1*y.1,x.1*y.2+x.2*y.1)
def jetM (k : V) : M := !![k.1,0; k.2,k.1]
def eps : V := (0,1)
def top (x : V) : Bit := x.2

set_option maxHeartbeats 1200000 in
theorem nonreduced :
    eps ≠ 0 ∧ jet eps eps = 0 ∧
    (∀ x, jet (1,0) x = x) ∧
    (∀ k x, act (jetM k) x = jet k x) ∧
    (∀ x, (∀ y, top (jet x y) = 0) → x = 0) ∧
    (∀ x, top (jet x x) = top (jet x 0)) ∧
    (∀ k, top (jet k (jet 0 0)) = tr (jetM k) ∧ tr (jetM k) = 0) := by decide

def proj (x : V) : Bit := x.1
theorem degenerate :
    ((0,1) : V) ≠ 0 ∧ (∀ y, proj ((0,1)*y) = 0) ∧
    ¬ (∀ x, (∀ y, proj (x*y) = 0) → x = 0) ∧
    (∀ x, proj (x^2) = proj (x*unit)) ∧
    tr (splitM (0,1)) = 1 ∧
    (∀ w : V, proj ((0,1)*w^2) ≠ tr (splitM (0,1))) := by decide

end Controls
end R09Pairing83
#check R09Pairing83.PairingTrace
#print R09Pairing83.PairingTrace
#print axioms R09Pairing83.PairingTrace
#check R09Pairing83.DyadicPair
#print R09Pairing83.DyadicPair
#print axioms R09Pairing83.DyadicPair
#check R09Pairing83.NormParity
#print R09Pairing83.NormParity
#print axioms R09Pairing83.NormParity
#check R09Pairing83.Composition
#print R09Pairing83.Composition
#print axioms R09Pairing83.Composition
#check R09Pairing83.Delivery
#print R09Pairing83.Delivery
#print axioms R09Pairing83.Delivery
#check R09Pairing83.Balanced
#print R09Pairing83.Balanced
#print axioms R09Pairing83.Balanced
#check R09Pairing83.consume
#print R09Pairing83.consume
#print axioms R09Pairing83.consume
#check R09Pairing83.balancedOfField
#print R09Pairing83.balancedOfField
#print axioms R09Pairing83.balancedOfField
#check R09Pairing83.consumeBalanced
#print R09Pairing83.consumeBalanced
#print axioms R09Pairing83.consumeBalanced
#check R09Pairing83.SingleCorrection
#print R09Pairing83.SingleCorrection
#print axioms R09Pairing83.SingleCorrection
#check R09Pairing83.compareSingle
#print R09Pairing83.compareSingle
#print axioms R09Pairing83.compareSingle
#check R09Pairing83.Controls.actualTrace
#print R09Pairing83.Controls.actualTrace
#print axioms R09Pairing83.Controls.actualTrace
#check R09Pairing83.Controls.splitLaw
#print R09Pairing83.Controls.splitLaw
#print axioms R09Pairing83.Controls.splitLaw
#check R09Pairing83.Controls.cancellation
#print R09Pairing83.Controls.cancellation
#print axioms R09Pairing83.Controls.cancellation
#check R09Pairing83.Controls.nonreduced
#print R09Pairing83.Controls.nonreduced
#print axioms R09Pairing83.Controls.nonreduced
#check R09Pairing83.Controls.degenerate
#print R09Pairing83.Controls.degenerate
#print axioms R09Pairing83.Controls.degenerate
#check R09Trace80.Decomposition.Perfect
#print R09Trace80.Decomposition.Perfect
#print axioms R09Trace80.Decomposition.Perfect
#check R09Trace80.VanDerBlij
#print R09Trace80.VanDerBlij
#print axioms R09Trace80.VanDerBlij
#check R09Trace80.FieldGoal
#print R09Trace80.FieldGoal
#print axioms R09Trace80.FieldGoal
#check R09Pairing83.sameCorrection
#print R09Pairing83.sameCorrection
#print axioms R09Pairing83.sameCorrection
#check R09Pairing83.singleIff
#print R09Pairing83.singleIff
#print axioms R09Pairing83.singleIff
