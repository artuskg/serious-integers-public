import R09Chart83Freeze
import R09Pairing83Freeze
import R09Blij83Freeze

open scoped NumberField nonZeroDivisors BigOperators Matrix
open NumberField R09Trace80
namespace R09Field85

/- The branches introduce their own names. Trace80 supplies the objects used
   in the literal right sides, with field universe 0 and no local instances. -/
theorem pairs :
    R09Chart83.DyadicPair = R09Pairing83.DyadicPair ∧
    R09Pairing83.DyadicPair = R09Blij83.DyadicPair ∧
    R09Blij83.DyadicPair = R09Chart83.DyadicPair ∧
    R09Chart83.DyadicPair =
      (∀ (F : Type) [Field F] [NumberField F] (I : FI F), I ≠ 0 →
        ∃ a ∈ I⁻¹, ∃ b ∈ I, ∃ u : 𝓞 F, a*b = 1+2*algebraMap (𝓞 F) F u) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem parities :
    R09Chart83.NormParity = R09Pairing83.NormParity ∧
    R09Pairing83.NormParity = R09Blij83.NormParity ∧
    R09Blij83.NormParity = R09Chart83.NormParity ∧
    R09Chart83.NormParity =
      (∀ (F : Type) [Field F] [NumberField F] (k : 𝓞 F),
        IsSquare (Algebra.norm ℚ (algebraMap (𝓞 F) F (1+4*k))) →
        ((Algebra.trace ℤ (𝓞 F) k : ℤ) : Bit) = 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem traces :
    R09Chart83.PairingTrace = R09Pairing83.PairingTrace ∧
    R09Pairing83.PairingTrace = R09Blij83.PairingTrace ∧
    R09Blij83.PairingTrace = R09Chart83.PairingTrace ∧
    R09Chart83.PairingTrace =
      (∀ (F : Type) [Field F] [NumberField F] (t : 𝓞 F →+ ℤ),
        Decomposition.Perfect t → ∃ w : 𝓞 F,
          (∀ x, parity (t (x^2) : Oct) = parity (t (x*w) : Oct)) ∧
          ∀ k : 𝓞 F, parity (t (k*w^2) : Oct) =
            ((Algebra.trace ℤ (𝓞 F) k : ℤ) : Bit)) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem literal : FieldGoal =
    (∀ (F : Type) [Field F] [NumberField F] (σ : F), FiniteUnramified σ →
      IsSquare (Algebra.norm ℚ σ) ∧
      ∀ (β : F) (I : FI F), β ≠ 0 → principal β * delta F = I ^ 2 →
        8 ∣ sig (negatives (β * σ)) - sig (negatives β) ∧
        4 ∣ negativeSum (negatives β) (negatives σ)) := rfl

def AbstractGoal : Prop :=
  R09Chart83.Target → R09Pairing83.PairingTrace → VanDerBlij → FieldGoal

theorem unbundled :
    R09Chart83.Composition = R09Pairing83.Composition ∧
    R09Pairing83.Composition = R09Blij83.SignedComposition ∧
    R09Pairing83.Composition =
      (R09Chart83.DyadicPair → R09Chart83.NormParity →
        R09Pairing83.PairingTrace → VanDerBlij → FieldGoal) :=
  ⟨rfl, rfl, rfl⟩

def ClosedGoal : Prop := FieldGoal ∧ FieldGoal

def GuardedGoal : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ β : F) (I : FI F),
    FiniteUnramified σ → β ≠ 0 → principal β * delta F = I ^ 2 →
    sig (negatives β) = 0 → |sig (negatives (β * σ))| ≤ 4 →
    sig (negatives (β * σ)) = 0

theorem sameGuard : GuardedGoal = R09Pairing83.Balanced ∧
    GuardedGoal = R09Blij83.Guarded := ⟨rfl,rfl⟩

def DegreeGoal : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ 4 →
    ∀ (σ β : F) (I : FI F), FiniteUnramified σ → β ≠ 0 →
      principal β * delta F = I ^ 2 → sig (negatives β) = 0 →
      sig (negatives (β * σ)) = 0

def NormGoal : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F), FiniteUnramified σ →
    IsSquare (Algebra.norm ℚ σ)

def ProjectionGoal : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ β : F) (I : FI F),
    FiniteUnramified σ → β ≠ 0 → principal β * delta F = I ^ 2 →
    IsSquare (Algebra.norm ℚ σ) ∧
    8 ∣ sig (negatives (β * σ)) - sig (negatives β) ∧
    4 ∣ negativeSum (negatives β) (negatives σ)

theorem consumeBoth (h : FieldGoal) : ProjectionGoal := by
  intro F _ _ σ β I hs hb hi
  obtain ⟨hn, all⟩ := h F σ hs
  obtain ⟨hd, he⟩ := all β I hb hi
  exact ⟨hn,hd,he⟩

theorem bounded (t : ℤ) (hd : 8 ∣ t) (h4 : |t| ≤ 4) : t = 0 := by
  rw [abs_le] at h4
  omega

theorem guardedConsumer (h : FieldGoal) : GuardedGoal := by
  intro F _ _ σ β I hs hb hi hz h4
  have hd := (consumeBoth h F σ β I hs hb hi).2.1
  rw [hz,sub_zero] at hd
  exact bounded _ hd h4

/- Independent arithmetic controls. The square branch, unit different,
   nonzero principal data and failure of the omitted guard all occur over ℚ. -/
theorem splitOne : FiniteUnramified (1 : ℚ) ∧ IsSquare (1 : ℚ) ∧
    IsSquare (Algebra.norm ℚ (1 : ℚ)) :=
  ⟨⟨one_ne_zero,Or.inl IsSquare.one⟩, IsSquare.one, by rw [map_one]; exact IsSquare.one⟩

theorem excludeZero (F : Type) [Field F] [NumberField F] :
    ¬ FiniteUnramified (0 : F) := fun h => h.1 rfl

theorem ratDifferent : differentIdeal ℤ (𝓞 ℚ) = ⊤ := by
  apply Ideal.absNorm_eq_one_iff.mp
  rw [NumberField.absNorm_differentIdeal ℚ (𝓞 ℚ), Rat.numberField_discr]
  rfl

theorem unitInput : (1 : ℚ) ≠ 0 ∧ (1 : FI ℚ) ≠ 0 ∧
    principal (1 : ℚ) * delta ℚ = (1 : FI ℚ) ^ 2 := by
  refine ⟨one_ne_zero,one_ne_zero,?_⟩
  rw [principal,delta,ratDifferent,FractionalIdeal.coeIdeal_top,
    FractionalIdeal.spanSingleton_one,one_mul,one_pow]

theorem ratSign : sig (negatives (1 : ℚ)) = 1 := by
  simp [sig,negatives,line]

theorem unguardedFails :
    FiniteUnramified (1 : ℚ) ∧ (1 : ℚ) ≠ 0 ∧
    principal (1 : ℚ) * delta ℚ = (1 : FI ℚ) ^ 2 ∧
    Module.finrank ℚ ℚ ≤ 4 ∧ |sig (negatives ((1 : ℚ) * 1))| ≤ 4 ∧
    sig (negatives ((1 : ℚ) * 1)) ≠ 0 :=
  ⟨splitOne.1, unitInput.1, unitInput.2.2, by simp, by rw [one_mul,ratSign]; decide,
    by rw [one_mul,ratSign]; decide⟩

/- Finite signs only. A true bit records a negative sign or a flip. -/
def base4 : Fin 4 → Bool := ![false,false,true,true]
def both4 : Fin 4 → Bool := ![true,false,true,false]
def pos4 : Fin 4 → Bool := ![true,true,false,false]

theorem cancel4 : sig base4 = 0 ∧ sig (twisted base4 both4) = 0 ∧
    negativeSum base4 both4 = 0 := by
  simp [sig,negativeSum,base4,both4,twisted,line,Fin.sum_univ_succ]

theorem plus4 : sig base4 = 0 ∧ sig (twisted base4 base4) = 4 ∧
    negativeSum base4 base4 = -2 ∧
    4 ∣ sig (twisted base4 base4) - sig base4 ∧
    ¬ 8 ∣ sig (twisted base4 base4) - sig base4 ∧
    ¬ 4 ∣ negativeSum base4 base4 := by
  norm_num [sig,negativeSum,base4,twisted,line,Fin.sum_univ_succ]

theorem minus4 : sig base4 = 0 ∧ sig (twisted base4 pos4) = -4 ∧
    negativeSum base4 pos4 = 2 ∧
    4 ∣ sig (twisted base4 pos4) - sig base4 ∧
    ¬ 8 ∣ sig (twisted base4 pos4) - sig base4 ∧
    ¬ 4 ∣ negativeSum base4 pos4 := by
  norm_num [sig,negativeSum,base4,pos4,twisted,line,Fin.sum_univ_succ]

def base8 : Fin 8 → Bool := ![false,false,false,false,true,true,true,true]

theorem escape8 : sig base8 = 0 ∧ sig (twisted base8 base8) = 8 ∧
    negativeSum base8 base8 = -4 ∧ 8 ∣ sig (twisted base8 base8) - sig base8 ∧
    4 ∣ negativeSum base8 base8 ∧ ¬ |sig (twisted base8 base8)| ≤ 4 := by
  norm_num [sig,negativeSum,base8,twisted,line,Fin.sum_univ_succ]

theorem emptySigns (b s : Fin 0 → Bool) :
    sig b = 0 ∧ sig (twisted b s) = 0 ∧ negativeSum b s = 0 := by
  simp [sig,negativeSum]

end R09Field85

set_option pp.explicit true
set_option pp.universes true
set_option pp.proofs true
set_option pp.maxSteps 1000000
#check @R09Field85.pairs
#print R09Field85.pairs
#print axioms R09Field85.pairs
#check @R09Field85.parities
#print R09Field85.parities
#print axioms R09Field85.parities
#check @R09Field85.traces
#print R09Field85.traces
#print axioms R09Field85.traces
#check @R09Field85.literal
#print R09Field85.literal
#print axioms R09Field85.literal
#check @R09Field85.AbstractGoal
#print R09Field85.AbstractGoal
#print axioms R09Field85.AbstractGoal
#check @R09Field85.unbundled
#print R09Field85.unbundled
#print axioms R09Field85.unbundled
#check @R09Field85.ClosedGoal
#print R09Field85.ClosedGoal
#print axioms R09Field85.ClosedGoal
#check @R09Field85.GuardedGoal
#print R09Field85.GuardedGoal
#print axioms R09Field85.GuardedGoal
#check @R09Field85.sameGuard
#print R09Field85.sameGuard
#print axioms R09Field85.sameGuard
#check @R09Field85.DegreeGoal
#print R09Field85.DegreeGoal
#print axioms R09Field85.DegreeGoal
#check @R09Field85.NormGoal
#print R09Field85.NormGoal
#print axioms R09Field85.NormGoal
#check @R09Field85.ProjectionGoal
#print R09Field85.ProjectionGoal
#print axioms R09Field85.ProjectionGoal
#check @R09Field85.consumeBoth
#print R09Field85.consumeBoth
#print axioms R09Field85.consumeBoth
#check @R09Field85.bounded
#print R09Field85.bounded
#print axioms R09Field85.bounded
#check @R09Field85.guardedConsumer
#print R09Field85.guardedConsumer
#print axioms R09Field85.guardedConsumer
#check @R09Field85.splitOne
#print R09Field85.splitOne
#print axioms R09Field85.splitOne
#check @R09Field85.excludeZero
#print R09Field85.excludeZero
#print axioms R09Field85.excludeZero
#check @R09Field85.ratDifferent
#print R09Field85.ratDifferent
#print axioms R09Field85.ratDifferent
#check @R09Field85.unitInput
#print R09Field85.unitInput
#print axioms R09Field85.unitInput
#check @R09Field85.ratSign
#print R09Field85.ratSign
#print axioms R09Field85.ratSign
#check @R09Field85.unguardedFails
#print R09Field85.unguardedFails
#print axioms R09Field85.unguardedFails
#check @R09Field85.base4
#print R09Field85.base4
#print axioms R09Field85.base4
#check @R09Field85.both4
#print R09Field85.both4
#print axioms R09Field85.both4
#check @R09Field85.pos4
#print R09Field85.pos4
#print axioms R09Field85.pos4
#check @R09Field85.cancel4
#print R09Field85.cancel4
#print axioms R09Field85.cancel4
#check @R09Field85.plus4
#print R09Field85.plus4
#print axioms R09Field85.plus4
#check @R09Field85.minus4
#print R09Field85.minus4
#print axioms R09Field85.minus4
#check @R09Field85.base8
#print R09Field85.base8
#print axioms R09Field85.base8
#check @R09Field85.escape8
#print R09Field85.escape8
#print axioms R09Field85.escape8
#check @R09Field85.emptySigns
#print R09Field85.emptySigns
#print axioms R09Field85.emptySigns
#check @R09Trace80.FI
#print R09Trace80.FI
#print axioms R09Trace80.FI
#check @R09Trace80.principal
#print R09Trace80.principal
#print axioms R09Trace80.principal
#check @R09Trace80.delta
#print R09Trace80.delta
#print axioms R09Trace80.delta
#check @R09Trace80.FiniteUnramified
#print R09Trace80.FiniteUnramified
#print axioms R09Trace80.FiniteUnramified
#check @R09Trace80.negatives
#print R09Trace80.negatives
#print axioms R09Trace80.negatives
#check @R09Trace80.sig
#print R09Trace80.sig
#print axioms R09Trace80.sig
#check @R09Trace80.twisted
#print R09Trace80.twisted
#print axioms R09Trace80.twisted
#check @R09Trace80.negativeSum
#print R09Trace80.negativeSum
#print axioms R09Trace80.negativeSum
#check @R09Trace80.Decomposition.Perfect
#print R09Trace80.Decomposition.Perfect
#print axioms R09Trace80.Decomposition.Perfect
#check @R09Trace80.VanDerBlij
#print R09Trace80.VanDerBlij
#print axioms R09Trace80.VanDerBlij
#check @R09Trace80.FieldGoal
#print R09Trace80.FieldGoal
#print axioms R09Trace80.FieldGoal
#check @R09Chart83.DyadicPair
#print R09Chart83.DyadicPair
#print axioms R09Chart83.DyadicPair
#check @R09Chart83.NormParity
#print R09Chart83.NormParity
#print axioms R09Chart83.NormParity
#check @R09Chart83.PairingTrace
#print R09Chart83.PairingTrace
#print axioms R09Chart83.PairingTrace
#check @R09Pairing83.DyadicPair
#print R09Pairing83.DyadicPair
#print axioms R09Pairing83.DyadicPair
#check @R09Pairing83.NormParity
#print R09Pairing83.NormParity
#print axioms R09Pairing83.NormParity
#check @R09Pairing83.PairingTrace
#print R09Pairing83.PairingTrace
#print axioms R09Pairing83.PairingTrace
#check @R09Blij83.DyadicPair
#print R09Blij83.DyadicPair
#print axioms R09Blij83.DyadicPair
#check @R09Blij83.NormParity
#print R09Blij83.NormParity
#print axioms R09Blij83.NormParity
#check @R09Blij83.PairingTrace
#print R09Blij83.PairingTrace
#print axioms R09Blij83.PairingTrace
#check @R09Pairing83.Balanced
#print R09Pairing83.Balanced
#print axioms R09Pairing83.Balanced
#check @R09Blij83.Guarded
#print R09Blij83.Guarded
#print axioms R09Blij83.Guarded
#check @R09Chart83.Target
#print R09Chart83.Target
#print axioms R09Chart83.Target
