import Mathlib

/-! Standalone arithmetic interface. Coordinates are x,u and y,v.
The trace, orientation, order and lift identities are inputs. -/
namespace R09Chord74

def Smooth (A B : ℤ) : Prop := 4*A^3 + 27*B^2 ≠ 0
def On (A B : ℤ) (x u : ℚ) : Prop := u^2 = x^3 + A*x + B
def chord (x u y v : ℚ) : ℚ := ((u-v)/(x-y))^2 - x - y
def Z (r : ℚ) : ℤ := r.den
def joint (x u y v : ℚ) : ℤ := Z (chord x u y v) * Z (chord x u y (-v))
def det (a b c d : ℤ) : ℤ := a*d - c*b
def sumCoeff (A B X D Y E : ℤ) : ℤ :=
  2*(X*E+Y*D)*(X*Y+A*D*E) + 4*B*D^2*E^2
def prodCoeff (A B X D Y E : ℤ) : ℤ :=
  (X*Y-A*D*E)^2 - 4*B*(X*E+Y*D)*D*E

def Vieta : Prop := ∀ (W S T : ℤ) (r s : ℚ), W ≠ 0 →
  W*(r+s) = (S : ℚ) → W*(r*s) = (T : ℚ) → Z r * Z s ∣ W

def Chords : Prop := ∀ (A B : ℤ) (x u y v : ℚ) (X D Y E : ℤ),
  Smooth A B → On A B x u → On A B y v → x ≠ y →
  D ≠ 0 → E ≠ 0 → x = (X : ℚ)/D → y = (Y : ℚ)/E →
  let r := chord x u y v
  let s := chord x u y (-v)
  let W := det X D Y E ^ 2
  W ≠ 0 ∧ (W : ℚ)*(r+s) = sumCoeff A B X D Y E ∧
    (W : ℚ)*(r*s) = prodCoeff A B X D Y E ∧
    0 < Z r ∧ 0 < Z s ∧ joint x u y v ∣ W

def Sign (e : ℤ) : Prop := e^2 = 1
def Lift (A B k ε σ h l : ℤ) (x u : ℚ) : Prop :=
  Sign σ ∧ (∃ w : ℤ, w ≠ 0 ∧ -ε*σ*k*l = w^2) ∧
  x = (k : ℚ)*h/l ∧ On A B x u

def Inputs (A B k ε σ ρ i Δ h l g n : ℤ) (x u y v : ℚ) : Prop :=
  Smooth A B ∧ k ≠ 0 ∧ Squarefree k ∧ Sign ε ∧ 0 < i ∧ Δ ≠ 0 ∧
  (det h l g n = i*Δ ∨ det h l g n = -(i*Δ)) ∧
  Lift A B k ε σ h l x u ∧ Lift A B k ε ρ g n y v

def Extracted (k ε σ ρ h l g n : ℤ) (x y : ℚ) : Prop :=
  ∃ m t : ℤ, 0 < m ∧ 0 < t ∧ l = -ε*σ*k*m^2 ∧ n = -ε*ρ*k*t^2 ∧
    x = ((-ε*σ*h : ℤ) : ℚ)/(m:ℚ)^2 ∧ y = ((-ε*ρ*g : ℤ) : ℚ)/(t:ℚ)^2 ∧
    k * det (-ε*σ*h) (m^2) (-ε*ρ*g) (t^2) = σ*ρ*det h l g n

def Reduction : Prop := ∀ (A B k ε σ ρ i Δ h l g n : ℤ) (x u y v : ℚ),
  Inputs A B k ε σ ρ i Δ h l g n x u y v →
  Extracted k ε σ ρ h l g n x y ∧ x ≠ y ∧ k ∣ i*Δ ∧ joint x u y v ∣ (i*Δ/k)^2

/-- The primitive quotient hypothesis is Bézout for the level form in dual coordinates. -/
def Quotient (l n Δ : ℤ) : Prop :=
  ∃ a b p q r s : ℤ, IsCoprime a b ∧ l = a*p+b*q ∧ n = a*r+b*s ∧ Δ = det p q r s
def Primitive : Prop := ∀ (k l n Δ : ℤ), k ∣ l → k ∣ n → Quotient l n Δ → k ∣ Δ

def Rescaled (A B c : ℤ) (x u y v : ℚ) : Prop :=
  let X := (c:ℚ)^2*x
  let U := (c:ℚ)^3*u
  let Y := (c:ℚ)^2*y
  let V := (c:ℚ)^3*v
  Smooth (c^4*A) (c^6*B) ∧ On (c^4*A) (c^6*B) X U ∧
  On (c^4*A) (c^6*B) Y V ∧ X ≠ Y ∧
  chord X U Y V = (c:ℚ)^2 * chord x u y v ∧
  chord X U Y (-V) = (c:ℚ)^2 * chord x u y (-v) ∧
  (chord X U Y V).den * Nat.gcd (chord x u y v).den (c^2).natAbs =
    (chord x u y v).den ∧
  (chord X U Y (-V)).den * Nat.gcd (chord x u y (-v)).den (c^2).natAbs =
    (chord x u y (-v)).den ∧
  joint X U Y V ∣ joint x u y v

def Scaling : Prop := ∀ (A B : ℤ) (x u y v : ℚ), Smooth A B →
  On A B x u → On A B y v → x ≠ y → ∀ c : ℤ, 0 < c → Rescaled A B c x u y v

def Target : Prop := Vieta ∧ Chords ∧ Reduction ∧ Primitive ∧ Scaling

def Application : Prop := ∀ (A B k ε σ ρ i Δ h l g n : ℤ) (x u y v : ℚ),
  Inputs A B k ε σ ρ i Δ h l g n x u y v →
  Extracted k ε σ ρ h l g n x y ∧ x ≠ y ∧ k ∣ i*Δ ∧
  (Quotient l n Δ → k ∣ Δ) ∧ joint x u y v ∣ (i*Δ/k)^2 ∧
  ∀ c : ℤ, 0 < c → Rescaled A B c x u y v ∧
    joint ((c:ℚ)^2*x) ((c:ℚ)^3*u) ((c:ℚ)^2*y) ((c:ℚ)^3*v) ∣ (i*Δ/k)^2

theorem consume (proof : Target) : Application := by
  intro A B k ε σ ρ i Δ h l g n x u y v data
  obtain ⟨ex, ne, kd, bound⟩ := proof.2.2.1 A B k ε σ ρ i Δ h l g n x u y v data
  refine ⟨ex, ne, kd, ?_, bound, ?_⟩
  · obtain ⟨m, t, _, _, hl, hn, _⟩ := ex
    apply proof.2.2.2.1 k l n Δ
    · exact ⟨-ε*σ*m^2, by rw [hl]; ring⟩
    · exact ⟨-ε*ρ*t^2, by rw [hn]; ring⟩
  · intro c hc
    obtain ⟨hs, _, _, _, _, _, _, hx, hy⟩ := data
    have scale := proof.2.2.2.2 A B x u y v hs hx.2.2.2 hy.2.2.2 ne c hc
    exact ⟨scale, dvd_trans scale.2.2.2.2.2.2.2.2 bound⟩

/- Closed controls for equations, without any field or window assertion. -/
theorem legal :
    Smooth (-16) 1 ∧ On (-16) 1 11 34 ∧ On (-16) 1 15 56 ∧ (11:ℚ) ≠ 15 ∧
    chord 11 34 15 56 = 17/4 ∧ chord 11 34 15 (-56) = 1921/4 ∧
    Z (chord 11 34 15 56) = 4 ∧ Z (chord 11 34 15 (-56)) = 4 ∧
    joint 11 34 15 56 = 16 ∧ joint 11 34 15 56 = det 11 1 15 1 ^ 2 := by
  unfold Smooth On
  decide +kernel

theorem near :
    Z (chord 11 34 15 56) ∣ det 11 1 15 1 ∧
    Z (chord 11 34 15 (-56)) ∣ det 11 1 15 1 ∧
    ¬ joint 11 34 15 56 ∣ det 11 1 15 1 := by
  decide +kernel

theorem equalExcluded :
    On (-16) 1 11 34 ∧ On (-16) 1 11 (-34) ∧
    (11:ℚ) = (22:ℚ)/2 ∧ det 11 1 22 2 = 0 ∧
    ¬ ((11:ℚ) ≠ (22:ℚ)/2) ∧
    (0:ℚ) * (chord 11 34 11 (-34) + chord 11 34 11 34) ≠ sumCoeff (-16) 1 11 1 11 1 := by
  unfold On
  decide +kernel

theorem unreduced :
    (11:ℚ) = (22:ℚ)/2 ∧ (15:ℚ) = (-45:ℚ)/(-3) ∧
    (2:ℤ) ≠ 0 ∧ (-3:ℤ) ≠ 0 ∧ (2:ℤ) ∣ 22 ∧ (3:ℤ) ∣ (-45) ∧
    det 22 2 (-45) (-3) = 24 ∧ joint 11 34 15 56 ∣ det 22 2 (-45) (-3) ^ 2 ∧
    ¬ joint 11 34 15 56 ∣ det 22 2 (-45) (-3) := by
  decide +kernel

theorem repeated :
    Smooth (-15) 0 ∧ On (-15) 0 0 0 ∧ On (-15) 0 4 2 ∧ (0:ℚ) ≠ 4 ∧
    chord 0 0 4 2 = -15/4 ∧ chord 0 0 4 (-2) = -15/4 ∧
    joint 0 0 4 2 = 16 ∧ joint 0 0 4 2 = det 0 1 4 1 ^ 2 := by
  unfold Smooth On
  decide +kernel

theorem doubleRoot :
    (4:ℚ)*(1/2 + 1/2) = 4 ∧ (4:ℚ)*(1/2 * (1/2)) = 1 ∧
    Z (1/2)*Z (1/2) = 4 ∧ ¬ Z (1/2)*Z (1/2) ∣ 2 := by
  decide +kernel

theorem negativeTwist :
    Inputs (-16) 1 (-2) 1 1 1 8 1 (-11) 2 (-15) 2 11 34 15 56 ∧
    Extracted (-2) 1 1 1 (-11) 2 (-15) 2 11 15 ∧
    (-2:ℤ) ∣ 8*1 ∧ ¬ (-2:ℤ) ∣ 1 ∧
    joint 11 34 15 56 = ((8:ℤ)*1/(-2))^2 ∧
    Rescaled (-16) 1 2 11 34 15 56 ∧ joint 44 272 60 448 = 1 ∧ On (2^4*(-16)) (2^6*1) 44 272 ∧
    On (2^4*(-16)) (2^6*1) 60 448 := by
  have hp : Prime (-2:ℤ) := by
    rw [Int.prime_iff_natAbs_prime]
    exact Nat.prime_two
  refine ⟨⟨?_, ?_, hp.squarefree, ?_, ?_, ?_, ?_,
      ⟨?_, ⟨2, ?_, ?_⟩, ?_, ?_⟩, ⟨?_, ⟨-2, ?_, ?_⟩, ?_, ?_⟩⟩,
      ⟨1, 1, ?_⟩, ?_⟩
  all_goals
    try unfold Rescaled
    try unfold On
    try unfold Smooth
    try unfold Sign
    decide +kernel

theorem primitiveControl :
    Quotient 2 8 32 ∧ Inputs (-16) 1 (-2) 1 1 1 1 32 (-11) 2 (-60) 8 11 34 15 56 ∧
    (-2:ℤ) ∣ 32 ∧ joint 11 34 15 56 ∣ ((1:ℤ)*32/(-2))^2 := by
  have hp : Prime (-2:ℤ) := by
    rw [Int.prime_iff_natAbs_prime]
    exact Nat.prime_two
  refine ⟨⟨1, 0, 2, 1, 8, 20, ⟨1, 0, ?_⟩, ?_⟩,
    ⟨?_, ?_, hp.squarefree, ?_, ?_, ?_, ?_,
      ⟨?_, ⟨2, ?_, ?_⟩, ?_, ?_⟩, ⟨?_, ⟨4, ?_, ?_⟩, ?_, ?_⟩⟩, ?_⟩
  all_goals
    try unfold Rescaled
    try unfold On
    try unfold Smooth
    try unfold Sign
    decide +kernel

theorem reverseOrientation :
    Inputs (-16) 1 (-2) (-1) (-1) (-1) 8 (-1) (-11) 2 (-15) 2 11 34 15 (-56) ∧
    joint 11 34 15 (-56) = ((8:ℤ)*(-1)/(-2))^2 := by
  have hp : Prime (-2:ℤ) := by
    rw [Int.prime_iff_natAbs_prime]
    exact Nat.prime_two
  refine ⟨⟨?_, ?_, hp.squarefree, ?_, ?_, ?_, ?_,
    ⟨?_, ⟨2, ?_, ?_⟩, ?_, ?_⟩, ⟨?_, ⟨-2, ?_, ?_⟩, ?_, ?_⟩⟩, ?_⟩
  all_goals
    try unfold On
    try unfold Smooth
    try unfold Sign
    decide +kernel

theorem squarefreeGuard :
    (-1:ℤ)*1*4*(-1) = 2^2 ∧ ¬ (4:ℤ) ∣ 2 ∧ ¬ (4:ℤ) ∣ (-1) := by
  decide +kernel

end R09Chord74
