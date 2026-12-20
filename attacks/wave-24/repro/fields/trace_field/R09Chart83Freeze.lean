import R09Trace80Apply

/- The inherited scoped NumberField notation supplies 𝓞, Matrix supplies !!,
   and the inherited Bit, Oct and FI abbreviations require no new instance.
   All field types here have universe zero. The trace on the right is regular. -/
open scoped NumberField Matrix
open NumberField R09Trace80
namespace R09Chart83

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

def Target : Prop := DyadicPair ∧ NormParity

def Composition : Prop :=
  DyadicPair → NormParity → PairingTrace → VanDerBlij → FieldGoal

/-- Both coordinates and the regular trace for any specified integral model. -/
def FieldUse : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F), FiniteUnramified σ →
    ∀ (I B : FI F), I ≠ 0 → principal σ = B^2 →
    ∀ (c : F) (k : 𝓞 F), σ*c^2 = algebraMap (𝓞 F) F (1+4*k) →
    ∃ a ∈ I⁻¹, ∃ b ∈ I, ∃ u : 𝓞 F, a*b = 1+2*algebraMap (𝓞 F) F u ∧
      Chart I⁻¹ a ∧ Chart (I*B)⁻¹ (a*c) ∧
      ((Algebra.trace ℤ (𝓞 F) k : ℤ) : Bit) = 0

/-- All the auxiliary witnesses may be supplied internally. -/
def ModelUse : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F), FiniteUnramified σ →
    ∀ I : FI F, I ≠ 0 →
    ∃ (B : FI F) (c : F) (k : 𝓞 F), principal σ = B^2 ∧
      σ*c^2 = algebraMap (𝓞 F) F (1+4*k) ∧
      ∃ a ∈ I⁻¹, ∃ b ∈ I, ∃ u : 𝓞 F, a*b = 1+2*algebraMap (𝓞 F) F u ∧
        Chart I⁻¹ a ∧ Chart (I*B)⁻¹ (a*c) ∧
        ((Algebra.trace ℤ (𝓞 F) k : ℤ) : Bit) = 0

def DetLaw : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ),
    ((1 + 4 • M).det : Oct) = 1 + 4 * (M.trace : Oct)

/- In the product control, decide computes (0 : ZMod 8 × ZMod 4) ≠ 1 directly.
   This avoids asking for a NeZero 1 instance for the product. -/
namespace Controls
/- Finite ring controls only. Reduction to the two residue fields forgets
   the nilpotent error. A product must equal one in the full quotient.
   Separate idempotents that work on their own factors can annihilate. -/
abbrev R := ZMod 8 × ZMod 4
def e : R := (1,0)
def f : R := (0,1)
def x : R := (3,3)
def red (z : R) : Bit × Bit := (parity z.1, ZMod.castHom (by decide : 2 ∣ 4) Bit z.2)

theorem simultaneous :
    (3 : R)*e + (3 : R)*f = x ∧ e+f = 1 ∧ x * (e+f) ≠ 1 ∧
    x * ((e+f) * (3,3)) = 1 := by decide

theorem radical :
    red (x * 1) = red 1 ∧ (x * 1 - 1)^3 = 0 ∧ x * 1 ≠ 1 ∧
    (x * 1 - 1)^2 ≠ 0 := by decide

theorem separate :
    e*e = e ∧ f*f = f ∧ e.1 = 1 ∧ f.2 = 1 ∧ e*f = 0 ∧
    (∀ r : R, e*(f*r) ≠ 1) := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,fun r => ?_⟩
  rw [← mul_assoc, show e*f = 0 by decide, zero_mul]
  decide

/- These are tests on integer matrices, with no field-order claim. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
def good : Mat := !![2,0;0,0]
def bad : Mat := !![1,0;0,0]
def mixed : Mat := !![1,1;2,3]

theorem evenExample :
    (1 + 4 • good).det = 9 ∧ IsSquare (1 + 4 • good).det ∧
      good.trace = 2 ∧ Even good.trace := by
  have h : (1 + 4 • good).det = 9 := by
    norm_num [Matrix.det_fin_two,good,Matrix.one_apply]
  have t : good.trace = 2 := by norm_num [Matrix.trace_fin_two,good]
  rw [h,t]
  exact ⟨rfl,⟨3,rfl⟩,rfl,⟨1,rfl⟩⟩

theorem oddExample :
    (1 + 4 • bad).det = 5 ∧ bad.trace = 1 ∧ Odd bad.trace ∧
      IsSquare ((1 + 4 • bad).det : ZMod 4) ∧
      ¬ IsSquare ((1 + 4 • bad).det : Oct) ∧ (bad.trace : Bit) ≠ 0 := by
  have h : (1 + 4 • bad).det = 5 := by
    norm_num [Matrix.det_fin_two,bad,Matrix.one_apply]
  have t : bad.trace = 1 := by norm_num [Matrix.trace_fin_two,bad]
  rw [h,t]
  refine ⟨rfl,rfl,⟨0,rfl⟩,⟨1,by decide⟩,?_,by decide⟩
  rintro ⟨y,hy⟩
  exact (by decide : ∀ z : Oct, (5 : ℤ) ≠ z*z) y hy

theorem modFourRival :
    ¬ (∀ M : Mat, IsSquare ((1 + 4 • M).det : ZMod 4) → (M.trace : Bit) = 0) :=
  fun h => oddExample.2.2.2.2.2 (h bad oddExample.2.2.2.1)

theorem mixedExample :
    mixed 0 1 ≠ 0 ∧ mixed 1 0 ≠ 0 ∧ (1 + 4 • mixed).det = 33 ∧
      mixed.trace = 4 ∧ ((1 + 4 • mixed).det : Oct) = 1 + 4 * (mixed.trace : Oct) := by
  have h : (1 + 4 • mixed).det = 33 := by
    norm_num [Matrix.det_fin_two,mixed,Matrix.one_apply]
  have t : mixed.trace = 4 := by norm_num [Matrix.trace_fin_two,mixed]
  rw [h,t]
  decide

end Controls

theorem useNorm (hn : NormParity) {F : Type} [Field F] [NumberField F]
    {σ c : F} {k : 𝓞 F} (hs : FiniteUnramified σ)
    (hk : σ*c^2 = algebraMap (𝓞 F) F (1+4*k)) :
    ((Algebra.trace ℤ (𝓞 F) k : ℤ) : Bit) = 0 := by
  apply hn F k
  rw [← hk,map_mul,map_pow]
  obtain ⟨q,hq⟩ := normSquare σ hs
  exact ⟨q * Algebra.norm ℚ c,by rw [hq]; ring⟩

theorem consume (hp : DyadicPair) (hn : NormParity) : FieldUse := by
  intro F _ _ σ hs I B hi hB c k hk
  obtain ⟨a,ha,b,hb,u,hu⟩ := hp F I hi
  exact ⟨a,ha,b,hb,u,hu,chartOfPair ha (by rwa [inv_inv]) (inv_ne_zero hi) u hu,
    twistChart hi hs.1 hB hk ha hb u hu,useNorm hn hs hk⟩

theorem supply (h : FieldUse) : ModelUse := by
  intro F _ _ σ hs I hi
  obtain ⟨B,hB⟩ := idealSquare σ hs
  obtain ⟨c,k,hk⟩ := integralModel σ hs
  exact ⟨B,c,k,hB,hk,h F σ hs I B hi hB c k hk⟩

theorem remaining (d : DyadicPair) (n : NormParity) (s : Composition) :
    PairingTrace → VanDerBlij → FieldGoal := s d n

end R09Chart83
#check R09Chart83.PairingTrace
#print R09Chart83.PairingTrace
#print axioms R09Chart83.PairingTrace
#check R09Chart83.DyadicPair
#print R09Chart83.DyadicPair
#print axioms R09Chart83.DyadicPair
#check R09Chart83.NormParity
#print R09Chart83.NormParity
#print axioms R09Chart83.NormParity
#check R09Chart83.Target
#print R09Chart83.Target
#print axioms R09Chart83.Target
#check R09Chart83.Composition
#print R09Chart83.Composition
#print axioms R09Chart83.Composition
#check R09Chart83.FieldUse
#print R09Chart83.FieldUse
#print axioms R09Chart83.FieldUse
#check R09Chart83.ModelUse
#print R09Chart83.ModelUse
#print axioms R09Chart83.ModelUse
#check R09Chart83.DetLaw
#print R09Chart83.DetLaw
#print axioms R09Chart83.DetLaw
#check R09Chart83.Controls.simultaneous
#print R09Chart83.Controls.simultaneous
#print axioms R09Chart83.Controls.simultaneous
#check R09Chart83.Controls.radical
#print R09Chart83.Controls.radical
#print axioms R09Chart83.Controls.radical
#check R09Chart83.Controls.separate
#print R09Chart83.Controls.separate
#print axioms R09Chart83.Controls.separate
#check R09Chart83.Controls.evenExample
#print R09Chart83.Controls.evenExample
#print axioms R09Chart83.Controls.evenExample
#check R09Chart83.Controls.oddExample
#print R09Chart83.Controls.oddExample
#print axioms R09Chart83.Controls.oddExample
#check R09Chart83.Controls.modFourRival
#print R09Chart83.Controls.modFourRival
#print axioms R09Chart83.Controls.modFourRival
#check R09Chart83.Controls.mixedExample
#print R09Chart83.Controls.mixedExample
#print axioms R09Chart83.Controls.mixedExample
#check R09Chart83.useNorm
#print R09Chart83.useNorm
#print axioms R09Chart83.useNorm
#check R09Chart83.consume
#print R09Chart83.consume
#print axioms R09Chart83.consume
#check R09Chart83.supply
#print R09Chart83.supply
#print axioms R09Chart83.supply
#check R09Chart83.remaining
#print R09Chart83.remaining
#print axioms R09Chart83.remaining
