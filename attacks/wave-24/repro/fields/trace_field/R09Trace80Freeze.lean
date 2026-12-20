import Mathlib

open scoped BigOperators Matrix NumberField nonZeroDivisors
namespace R09Trace80

abbrev Bit := ZMod 2
abbrev Oct := ZMod 8
def parity : Oct →+* Bit := ZMod.castHom (by decide : 2 ∣ 8) Bit
def signOf (b : Bit) : ℤ := if b = 0 then 1 else -1

/-- Reduction of one dyadic factor with generator of the maximal ideal.
The functional already includes the generator of the inverse different. -/
structure Place where
  R : Type
  [ringR : CommRing R]
  [finR : Finite R]
  [charR : CharP R 2]
  K : Type
  [fieldK : Field K]
  [finK : Finite K]
  [charK : CharP K 2]
  [alg : Algebra Bit K]
  π : R
  e : ℕ
  pos : 0 < e
  nil : π ^ e = 0
  last : π ^ (e - 1) ≠ 0
  res : R →+* K
  onto : Function.Surjective res
  ker : ∀ x, res x = 0 ↔ π ∣ x
  T : R →+ Bit
  perfect : ∀ x, (∀ y, T (x * y) = 0) → x = 0

attribute [instance] Place.ringR Place.finR Place.charR Place.fieldK Place.finK
  Place.charK Place.alg

def characteristic (D : Place) (w : D.R) : Prop :=
  ∀ x : D.R, D.T (x ^ 2) = D.T (x * w)

def correction (D : Place) (w k : D.R) : Bit := D.T (k * w ^ 2)

noncomputable def residueTrace (D : Place) (a : D.K) : Bit :=
  Algebra.trace Bit D.K a

def LocalLaw : Prop :=
  ∀ (D : Place) (w : D.R), characteristic D w →
    (∀ n ≤ D.e, ∀ x : D.R,
      (∀ y, D.T (x * (D.π ^ n * y)) = 0) ↔ D.π ^ (D.e - n) ∣ x) ∧
    D.π ^ (D.e / 2) ∣ w ∧
    (Even D.e → w ^ 2 = 0 ∧ ∀ k, correction D w k = 0) ∧
    (Odd D.e → ¬ D.π ^ (D.e / 2 + 1) ∣ w ∧ ∃ k, correction D w k ≠ 0) ∧
    (∀ b, correction D w (b ^ 2 + b) = 0) ∧
    (∀ k, correction D w k = (D.e : Bit) * residueTrace D (D.res k)) ∧
    (∀ a, residueTrace D a = 0 ↔ ∃ b : D.K, b ^ 2 + b = a)

structure NormInput (N : ℚ) where
  q : ℚ
  signed : N = q ^ 2 ∨ N = -(q ^ 2)
  g : ℚ_[2]
  n : ℕ
  M : Matrix (Fin n) (Fin n) ℤ_[2]
  localNorm : (N : ℚ_[2]) = g ^ 2 * (↑(Matrix.det (1 + 4 • M) : ℤ_[2]) : ℚ_[2])

def NormLaw : Prop := ∀ (N : ℚ), NormInput N → IsSquare N

/-- Common completed lattice in local coordinates. T is reduced modulo eight.
A is written additively, and represents the narrow class group. -/
structure Packet where
  n : ℕ
  D : Fin n → Place
  O : Type
  [ringO : CommRing O]
  red : O →+* ((i : Fin n) → (D i).R)
  onto : Function.Surjective red
  ker : ∀ x, red x = 0 ↔ (2 : O) ∣ x
  T : O →+ Oct
  trace : ∀ x, parity (T x) = ∑ i, (D i).T (red x i)
  κ : O
  w : O
  v : O
  cw : ∀ x, parity (T (x ^ 2)) = parity (T (x * w))
  cv : ∀ x, parity (T ((1 + 4 * κ) * x ^ 2)) =
    parity (T ((1 + 4 * κ) * (x * v)))
  A : Type
  [groupA : AddCommGroup A]
  p : Fin n → A
  ψ : A →+ Bit
  two : ∑ i, (D i).e • p i = 0
  split : ∀ i, ψ (p i) = 0 ↔ ∃ b : (D i).K,
    b ^ 2 + b = (D i).res (red κ i)

attribute [instance] Packet.ringO Packet.groupA

def Packet.base (P : Packet) : Oct := P.T (P.w ^ 2)
def Packet.twist (P : Packet) : Oct := P.T ((1 + 4 * P.κ) * P.v ^ 2)
def Packet.bit (P : Packet) (i : Fin P.n) : Bit :=
  correction (P.D i) (P.red P.w i) (P.red P.κ i)

def TransportLaw : Prop :=
  ∀ P : Packet,
    (∀ z, P.T ((P.w + 2 * z) ^ 2) = P.base) ∧
    (2 : P.O) ∣ P.v - P.w ∧
    P.twist = P.base + 4 * P.T (P.κ * P.w ^ 2) ∧
    (∀ i, signOf (P.bit i) = signOf (P.ψ (P.p i)) ^ (P.D i).e) ∧
    (∏ i, signOf (P.bit i)) = 1 ∧
    parity (P.T (P.κ * P.w ^ 2)) = 0 ∧ P.twist = P.base

def line (b : Bool) : ℤ := if b then -1 else 1
def sig {ι : Type} [Fintype ι] (b : ι → Bool) : ℤ := ∑ i, line (b i)
def twisted {ι : Type} (b s : ι → Bool) : ι → Bool := fun i => xor (b i) (s i)
def negativeSum {ι : Type} [Fintype ι] (b s : ι → Bool) : ℤ :=
  ∑ i, if s i then line (b i) else 0

structure Wu {ι : Type} [Fintype ι] (P : Packet) (b s : ι → Bool) : Prop where
  base : (sig b : Oct) = P.base
  twist : (sig (twisted b s) : Oct) = P.twist

def SignatureLaw : Prop :=
  ∀ (ι : Type) [Fintype ι] (b s : ι → Bool) (P : Packet), Wu P b s →
    sig (twisted b s) - sig b = -2 * negativeSum b s ∧
    8 ∣ sig (twisted b s) - sig b ∧ 4 ∣ negativeSum b s

def Component : Prop := LocalLaw ∧ NormLaw ∧ TransportLaw ∧ SignatureLaw

def Quartic : Prop :=
  ∀ (b s : Fin 4 → Bool) (P : Packet), Wu P b s →
    sig b = 0 → |sig (twisted b s)| ≤ 4 → sig (twisted b s) = 0

theorem consume (h : Component) : Quartic := by
  intro b s P hw hb hbound
  have hd := (h.2.2.2 _ b s P hw).2.1
  rw [abs_le] at hbound
  omega

/- The full field specification is distinct from Component. The real index runs over
all embeddings into ℝ. A complex pair adds zero. -/
open NumberField
abbrev FI (F : Type) [Field F] [NumberField F] := FractionalIdeal (𝓞 F)⁰ F
noncomputable def principal {F : Type} [Field F] [NumberField F] (a : F) : FI F :=
  FractionalIdeal.spanSingleton (𝓞 F)⁰ a
noncomputable def delta (F : Type) [Field F] [NumberField F] : FI F :=
  (differentIdeal ℤ (𝓞 F) : FI F)

def FiniteUnramified {F : Type} [Field F] [NumberField F] (σ : F) : Prop :=
  σ ≠ 0 ∧ (IsSquare σ ∨ ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E),
    Module.finrank F E = 2 ∧ differentIdeal (𝓞 F) (𝓞 E) = ⊤ ∧
    IsSquare (algebraMap F E σ))

noncomputable def negatives {F : Type} [Field F] [NumberField F] (a : F) :
    (F →ₐ[ℚ] ℝ) → Bool := fun τ => decide (τ a < 0)

def SelfDual {F : Type} [Field F] [NumberField F] (β : F) (L : FI F) : Prop :=
  ∀ x : F, x ∈ L ↔ ∀ y ∈ L, ∃ z : ℤ, Algebra.trace ℚ F (β * x * y) = (z : ℚ)

def LatticeLaw : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ β : F) (I B : FI F),
    σ ≠ 0 → β ≠ 0 → principal β * delta F = I ^ 2 → principal σ = B ^ 2 →
    SelfDual β I⁻¹ ∧ SelfDual (β * σ) (I * B)⁻¹

def FieldGoal : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F), FiniteUnramified σ →
    IsSquare (Algebra.norm ℚ σ) ∧
    ∀ (β : F) (I : FI F), β ≠ 0 → principal β * delta F = I ^ 2 →
      8 ∣ sig (negatives (β * σ)) - sig (negatives β) ∧
      4 ∣ negativeSum (negatives β) (negatives σ)

/-- Named unfinished arithmetic maps. The packet need only be supplied after
both concrete trace lattices have been shown self-dual. -/
structure Bridges : Prop where
  norm : ∀ (F : Type) [Field F] [NumberField F] (σ : F), FiniteUnramified σ →
    Nonempty (NormInput (Algebra.norm ℚ σ))
  ideals : ∀ (F : Type) [Field F] [NumberField F] (σ : F), FiniteUnramified σ →
    ∃ B : FI F, principal σ = B ^ 2
  completion : ∀ (F : Type) [Field F] [NumberField F] (σ β : F) (I B : FI F),
    FiniteUnramified σ → β ≠ 0 → principal β * delta F = I ^ 2 → principal σ = B ^ 2 →
    SelfDual β I⁻¹ → SelfDual (β * σ) (I * B)⁻¹ →
    ∃ P : Packet, Wu P (negatives β) (negatives σ)

def Target : Prop := Component ∧ LatticeLaw ∧ (Bridges → FieldGoal)

theorem consumer (h : Target) : Quartic ∧ (Bridges → FieldGoal) :=
  ⟨consume h.1, h.2.2⟩

namespace Controls

def oddChar (w : ℤ) := ∀ x : ℤ, 2 ∣ x ^ 2 - x * w
theorem oddLine : oddChar 1 ∧ oddChar 3 ∧ oddChar 5 ∧
    (3 : Oct) ^ 2 = 1 ∧ (5 : Oct) ^ 2 = 1 ∧ (1 : ℤ) * 1 = 1 := by
  have a : ∀ j : ℤ, oddChar (1 + 2 * j) := by
    intro j x
    have h : 2 ∣ x * (x - 1) := by
      rcases Int.even_or_odd x with ⟨k,h⟩ | ⟨k,h⟩
      · exact ⟨k * (x - 1), by rw [h]; ring⟩
      · exact ⟨x * k, by rw [h]; ring⟩
    convert dvd_sub h (dvd_mul_of_dvd_left (dvd_refl (2 : ℤ)) (x * j)) using 1
    ring
  exact ⟨a 0, a 1, a 2, by decide, by decide, by decide⟩

theorem wrongLine : ¬ oddChar 2 ∧ (2 : Oct) ^ 2 ≠ 1 := by
  exact ⟨fun h => (by decide : ¬ (2 : ℤ) ∣ 1 ^ 2 - 1 * 2) (h 1), by decide⟩

def hyper (x y : ℤ × ℤ) := x.1 * y.2 + x.2 * y.1
theorem hyperbolic : (∀ x, 2 ∣ hyper x x - hyper x (0, 0)) ∧
    (∀ a b : ℤ, 8 ∣ hyper (2*a, 2*b) (2*a, 2*b)) ∧
    hyper (1,0) (0,1) = 1 ∧ hyper (0,1) (1,0) = 1 := by
  refine ⟨fun x => ⟨x.1*x.2, ?_⟩, fun a b => ⟨a*b, ?_⟩, by decide, by decide⟩ <;>
    simp [hyper] <;> ring

/-- Highest coefficient of the truncated product, in increasing degree order. -/
def top2 (x y : Bit × Bit) := x.1*y.2 + x.2*y.1
def top3 (x y : Bit × Bit × Bit) := x.1*y.2.2 + x.2.1*y.2.1 + x.2.2*y.1
def jet3 (x y : Bit × Bit × Bit) : Bit × Bit × Bit :=
  (x.1*y.1, x.1*y.2.1 + x.2.1*y.1, top3 x y)

theorem e1 : (∀ x : Bit, x ^ 2 = x * 1) ∧ (1 : Bit) * 1 ^ 2 = 1 ∧
    (0 : Bit) * 1 ^ 2 = 0 := by decide

theorem e2 : (∀ x, top2 x x = top2 x (0,0)) ∧ (∀ k, top2 k (0,0) = 0) ∧
    (∀ x, (∀ y, top2 x y = 0) → x = (0,0)) := by decide

theorem e3 : (∀ x, top3 x x = top3 x (0,1,0)) ∧
    jet3 (0,1,0) (0,1,0) = (0,0,1) ∧ (∀ k, top3 k (0,0,1) = k.1) ∧
    (∀ x, (∀ y, top3 x y = 0) → x = (0,0,0)) := by decide

theorem wrongJet : top3 (1,0,0) (1,0,0) ≠ top3 (1,0,0) (1,0,1) := by decide

theorem deletion : (1 : Bit) + 1 = 0 ∧ (1 : Bit) ≠ 0 ∧
    signOf 1 * signOf 1 = 1 ∧ signOf 1 ≠ 1 ∧ (4 : Oct) + 4 = 0 ∧ (4 : Oct) ≠ 0 :=
  by decide

theorem boundary : (8 : ℤ) ∣ 0 ∧ ¬ (8 : ℤ) ∣ 4 ∧ ¬ (8 : ℤ) ∣ -4 ∧
    ((4 : ℤ) : Oct) = ((-4 : ℤ) : Oct) ∧ |(8 : ℤ)| > 4 := by decide

def simple : Place where
  R := Bit
  K := Bit
  π := 0
  e := 1
  pos := by decide
  nil := by decide
  last := by decide
  res := RingHom.id _
  onto := Function.surjective_id
  ker := by simp
  T := AddMonoidHom.id _
  perfect := by intro x h; simpa using h 1

theorem localWitness : characteristic simple 1 ∧ correction simple 1 1 = 1 ∧
    correction simple 1 0 = 0 := by
  exact ⟨e1.1, e1.2⟩

def twoTrace : (Fin 2 → ℤ) →+ Oct where
  toFun x := ↑(x 0) - ↑(x 1)
  map_zero' := by simp
  map_add' x y := by simp; ring

def reduceTwo : (Fin 2 → ℤ) →+* (Fin 2 → Bit) :=
  RingHom.pi (fun i => (Int.castRingHom Bit).comp (Pi.evalRingHom _ i))

set_option maxHeartbeats 1800000 in
def examplePacket : Packet where
  n := 2
  D := fun _ => simple
  O := Fin 2 → ℤ
  red := reduceTwo
  onto := by
    change Function.Surjective reduceTwo
    intro x
    refine ⟨fun i => ((x i).val : ℤ), ?_⟩
    funext i
    change (((x i : Bit).val : ℤ) : Bit) = (x i : Bit)
    simp
  ker := by
    change ∀ x, reduceTwo x = 0 ↔ (2 : Fin 2 → ℤ) ∣ x
    intro x
    constructor
    · intro h
      have hd : ∀ i, (2 : ℤ) ∣ x i := by
        intro i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) 2).mp (congrFun h i)
      choose z hz using hd
      exact ⟨z, funext hz⟩
    · rintro ⟨y,rfl⟩
      funext i
      change ((2 * y i : ℤ) : Bit) = 0
      simp [show (2 : Bit) = 0 by decide]
  T := twoTrace
  trace := by
    intro x
    change parity ((x 0 : Oct) - (x 1 : Oct)) = ∑ i : Fin 2, (x i : Bit)
    rw [Fin.sum_univ_two, map_sub, map_intCast, map_intCast]
    generalize (x 0 : Bit) = a
    generalize (x 1 : Bit) = b
    exact (by decide : ∀ a b : Bit, a - b = a + b) a b
  κ := 1
  w := 1
  v := 1
  cw := by
    intro x
    change parity (↑(x 0 ^ 2) - ↑(x 1 ^ 2)) = parity (↑(x 0 * 1) - ↑(x 1 * 1))
    simp only [map_sub, map_pow, map_intCast, Int.cast_pow, mul_one]
    rw [e1.1, e1.1, mul_one, mul_one]
  cv := by
    intro x
    change parity (↑((1 + 4 * 1) * x 0 ^ 2 : ℤ) - ↑((1 + 4 * 1) * x 1 ^ 2 : ℤ)) =
      parity (↑((1 + 4 * 1) * (x 0 * 1)) - ↑((1 + 4 * 1) * (x 1 * 1)))
    simp only [map_sub, map_pow, map_mul, map_intCast, Int.cast_mul, Int.cast_pow, mul_one]
    rw [e1.1, e1.1, mul_one, mul_one]
  A := Bit
  p := fun _ => 1
  ψ := AddMonoidHom.id _
  two := by rw [Fin.sum_univ_two]; change (1 : ℕ) • (1 : Bit) + (1 : ℕ) • (1 : Bit) = 0; decide
  split := by
    intro i
    exact (by decide : (1 : Bit) = 0 ↔ ∃ b : Bit, b ^ 2 + b = 1)

def b4 : Fin 4 → Bool := ![false,true,false,true]
def s4 : Fin 4 → Bool := ![true,true,false,false]
theorem simultaneous : Wu examplePacket b4 s4 ∧ sig b4 = 0 ∧
    |sig (twisted b4 s4)| ≤ 4 ∧ sig (twisted b4 s4) = 0 ∧
    (∀ i, examplePacket.bit i = 1) ∧ s4 0 = true := by
  have h : sig b4 = 0 := by simp [sig, b4, Fin.sum_univ_succ, line]
  have k : sig (twisted b4 s4) = 0 := by
    simp [sig, b4, s4, twisted, Fin.sum_univ_succ, line]
  refine ⟨⟨?_,?_⟩, h, by rw [k]; decide, k, ?_, rfl⟩
  · rw [h]; rfl
  · rw [k]; rfl
  · intro i; rfl

theorem normWitness : Nonempty (NormInput 1) := by
  refine ⟨⟨1, Or.inl (by norm_num), 1, 1, 0, ?_⟩⟩
  simp

theorem sharpBoundary : (∀ t : ℤ, |t| ≤ 4 → 8 ∣ t → t = 0) ∧
    (∃ t : ℤ, |t| ≤ 4 ∧ 4 ∣ t ∧ t ≠ 0) := by
  refine ⟨fun t ht hd => ?_, ⟨4, by decide⟩⟩
  rw [abs_le] at ht
  omega

/-- The shortcut that every place contributes trivially fails on identical data. -/
theorem rival : ¬ (∀ i, examplePacket.bit i = 0) := by
  intro h
  exact deletion.2.1 ((simultaneous.2.2.2.2.1 ⟨0,by decide⟩).symm.trans (h ⟨0,by decide⟩))

end Controls
end R09Trace80

#check R09Trace80.LocalLaw
#print R09Trace80.LocalLaw
#print axioms R09Trace80.LocalLaw
#check R09Trace80.NormLaw
#print R09Trace80.NormLaw
#print axioms R09Trace80.NormLaw
#check R09Trace80.TransportLaw
#print R09Trace80.TransportLaw
#print axioms R09Trace80.TransportLaw
#check R09Trace80.SignatureLaw
#print R09Trace80.SignatureLaw
#print axioms R09Trace80.SignatureLaw
#check R09Trace80.Component
#print R09Trace80.Component
#print axioms R09Trace80.Component
#check R09Trace80.Quartic
#print R09Trace80.Quartic
#print axioms R09Trace80.Quartic
#check R09Trace80.LatticeLaw
#print R09Trace80.LatticeLaw
#print axioms R09Trace80.LatticeLaw
#check R09Trace80.FieldGoal
#print R09Trace80.FieldGoal
#print axioms R09Trace80.FieldGoal
#check R09Trace80.Target
#print R09Trace80.Target
#print axioms R09Trace80.Target
#check R09Trace80.consume
#print R09Trace80.consume
#print axioms R09Trace80.consume
#check R09Trace80.consumer
#print R09Trace80.consumer
#print axioms R09Trace80.consumer
#check R09Trace80.Controls.oddLine
#print R09Trace80.Controls.oddLine
#print axioms R09Trace80.Controls.oddLine
#check R09Trace80.Controls.wrongLine
#print R09Trace80.Controls.wrongLine
#print axioms R09Trace80.Controls.wrongLine
#check R09Trace80.Controls.hyperbolic
#print R09Trace80.Controls.hyperbolic
#print axioms R09Trace80.Controls.hyperbolic
#check R09Trace80.Controls.e1
#print R09Trace80.Controls.e1
#print axioms R09Trace80.Controls.e1
#check R09Trace80.Controls.e2
#print R09Trace80.Controls.e2
#print axioms R09Trace80.Controls.e2
#check R09Trace80.Controls.e3
#print R09Trace80.Controls.e3
#print axioms R09Trace80.Controls.e3
#check R09Trace80.Controls.wrongJet
#print R09Trace80.Controls.wrongJet
#print axioms R09Trace80.Controls.wrongJet
#check R09Trace80.Controls.deletion
#print R09Trace80.Controls.deletion
#print axioms R09Trace80.Controls.deletion
#check R09Trace80.Controls.boundary
#print R09Trace80.Controls.boundary
#print axioms R09Trace80.Controls.boundary
#check R09Trace80.Controls.localWitness
#print R09Trace80.Controls.localWitness
#print axioms R09Trace80.Controls.localWitness
#check R09Trace80.Controls.simultaneous
#print R09Trace80.Controls.simultaneous
#print axioms R09Trace80.Controls.simultaneous
#check R09Trace80.Controls.normWitness
#print R09Trace80.Controls.normWitness
#print axioms R09Trace80.Controls.normWitness
#check R09Trace80.Controls.rival
#print R09Trace80.Controls.rival
#print axioms R09Trace80.Controls.rival
#check R09Trace80.Controls.sharpBoundary
#print R09Trace80.Controls.sharpBoundary
#print axioms R09Trace80.Controls.sharpBoundary
#check FractionalIdeal.dual_eq_mul_inv
#check FractionalIdeal.mem_dual
#check FractionalIdeal.dual_inv
#check FractionalIdeal.dual_mul_self
#check FractionalIdeal.spanSingleton_mul_spanSingleton
#check FractionalIdeal.spanSingleton_le_iff_mem
#check coeIdeal_differentIdeal
#check FiniteField.frobeniusAlgEquiv_apply
#check PadicInt.toZModPow
