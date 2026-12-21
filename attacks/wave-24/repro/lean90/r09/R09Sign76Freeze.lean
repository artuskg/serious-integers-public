import Mathlib

/-! The comparison uses multiplicative groups. In the arithmetic specialization E, K
are the groups of nonzero elements, D the fractional divisors off S, C the ordinary
quartic class group and L its localization. P indexes all finite primes. -/
namespace Sign76

def square (A : Type) [CommGroup A] : A →* A where
  toFun x := x ^ 2
  map_one' := one_pow _
  map_mul' x y := mul_pow x y 2

abbrev Two (A : Type) [CommGroup A] := (square A).ker

abbrev Bit := Multiplicative (ZMod 2)
abbrev UnitBits (n : ℕ) := (Fin n → Bit) × Bit

/-- The free coordinates modulo two and the root-of-unity coordinate are joint. -/
structure Arithmetic (K P D C L : Type) [CommGroup K] [CommGroup D] [CommGroup C]
    [CommGroup L] (S : Finset P) (r₁ r₂ : ℕ) where
  div : K →* D
  ord : P → D → ℤ
  halves : ∀ d, (∀ p, p ∉ S → Even (ord p d)) ↔ ∃ j, d = j ^ 2
  unique : ∀ a b : D, a ^ 2 = b ^ 2 → a = b
  cl : D →* L
  onto : Function.Surjective cl
  principal : ∀ d, cl d = 1 ↔ ∃ x, div x = d
  loc : C →* L
  localizes : Function.Surjective loc
  rank : ℕ
  rank_eq : rank + 1 = r₁ + r₂ + S.card
  bits : div.ker →* UnitBits rank
  units_onto : Function.Surjective bits
  units_kernel : ∀ u, bits u = 1 ↔ ∃ v : div.ker, u = v ^ 2

/-- One point per character in one common twist. The supplied predicate represents
the point conditions. A single marking is evaluated on both endpoints in order. -/
structure Roster (X E K : Type) [CommGroup X] [CommGroup E] [CommGroup K] (ω : X) where
  point : E → Prop
  δ : E
  a : X → E
  p : X → E
  y : X → E
  legal : ∀ i, point (p i)
  twist : ∀ i, p i = δ * a i * y i ^ 2
  mark : E → E → K

variable {X E K P D C L : Type} [CommGroup X] [CommGroup E] [CommGroup K]
  [CommGroup D] [CommGroup C] [CommGroup L] {ω : X}

def Roster.θ (R : Roster X E K ω) (i : X) : K := R.mark (R.p i) (R.p (i * ω))

def SamePair (ω i j : X) : Prop := i = j ∨ i = j * ω

def Ordinary (R : Roster X E K ω) : Prop :=
  ∀ i j x, R.θ i = R.θ j * x ^ 2 → SamePair ω i j

def Projective (R : Roster X E K ω) (q : ℚˣ →* K) : Prop :=
  ∀ i j b x, R.θ i = q b * R.θ j * x ^ 2 → SamePair ω i j

def Adjusted (R : Roster X E K ω) (q : ℚˣ →* K) (m : X → ℚˣ) (i : X) : K :=
  q (m i) * R.θ i

def Corrected {S : Finset P} {r₁ r₂ : ℕ} (A : Arithmetic K P D C L S r₁ r₂)
    (z : X → K) (d : D) : Prop :=
  ∀ i p, p ∉ S → Even (A.ord p (A.div (z i) * d))

def SignedTarget : Prop :=
  ∀ {X E K P D C L : Type} [CommGroup X] [Finite X] [CommGroup E] [CommGroup K]
    [CommGroup D] [CommGroup C] [Finite C] [CommGroup L] [Finite L]
    {r₁ r₂ : ℕ} (ω : X), ω ≠ 1 → ω ^ 2 = 1 →
    ∀ (R : Roster X E K ω) (q : ℚˣ →* K)
      (realPlace : K →* ℝˣ), realPlace (q (-1)) = -1 →
    Projective R q →
    ∀ (A : Arithmetic K P D C L ∅ r₁ r₂) (different : D)
      (m : X → ℚˣ), (∀ i, 0 < (m i : ℚ)) →
    Corrected A (Adjusted R q m) different →
    Nat.card X ≤ 2 ^ (r₁ + r₂) * Nat.card (Two C)

def OrdinaryTarget : Prop :=
  ∀ {X E K P D C L : Type} [CommGroup X] [Finite X] [CommGroup E] [CommGroup K]
    [CommGroup D] [CommGroup C] [Finite C] [CommGroup L] [Finite L]
    {r₁ r₂ : ℕ} {S : Finset P} (ω : X), ω ≠ 1 → ω ^ 2 = 1 →
    ∀ (R : Roster X E K ω), Ordinary R →
    ∀ (A : Arithmetic K P D C L S r₁ r₂) (offset : D),
    Corrected A R.θ offset →
    Nat.card X ≤ 2 ^ (1 + r₁ + r₂ + S.card) * Nat.card (Two C)

def Target : Prop := SignedTarget ∧ OrdinaryTarget

/-- The field comparison is only applied after a twist has been supplied. -/
theorem consume (t : Target) [Finite X] [Finite C] [Finite L]
    {r₁ r₂ : ℕ} (w : X) (ne : w ≠ 1) (sq : w ^ 2 = 1)
    (R : Roster X E K w) (q : ℚˣ →* K)
    (ρ : K →* ℝˣ) (neg : ρ (q (-1)) = -1) (sep : Projective R q)
    (A : Arithmetic K P D C L ∅ r₁ r₂) (different : D)
    (m : X → ℚˣ) (pos : ∀ i, 0 < (m i : ℚ))
    (ok : Corrected A (Adjusted R q m) different) :
    Nat.card X ≤ 2 ^ (r₁ + r₂) * Nat.card (Two C) ∧
    (r₁ + r₂ = 4 → Nat.card X ≤ 16 * Nat.card (Two C)) ∧
    (r₁ + r₂ = 3 → Nat.card X ≤ 8 * Nat.card (Two C)) := by
  have h := t.1 w ne sq R q ρ neg sep A different m pos ok
  exact ⟨h, fun e => by rw [e] at h; exact h, fun e => by rw [e] at h; exact h⟩

theorem consumeOrdinary (t : Target) [Finite X] [Finite C] [Finite L]
    {r₁ r₂ : ℕ} {S : Finset P} (w : X) (ne : w ≠ 1) (sq : w ^ 2 = 1)
    (R : Roster X E K w) (sep : Ordinary R)
    (A : Arithmetic K P D C L S r₁ r₂) (offset : D)
    (ok : Corrected A R.θ offset) (sig : r₁ + r₂ ≤ 4) :
    Nat.card X ≤ 2 ^ (1 + r₁ + r₂ + S.card) * Nat.card (Two C) ∧
    Nat.card X ≤ 2 ^ (5 + S.card) * Nat.card (Two C) ∧
    (S.card ≤ 8 → Nat.card X ≤ 2 ^ 13 * Nat.card (Two C)) ∧
    (S.card ≤ 4 → Nat.card X ≤ 2 ^ 9 * Nat.card (Two C)) ∧
    (∀ ν : ℕ, S.card ≤ 4 * (1 + ν) → Nat.card X ≤ 2 ^ (9 + 4 * ν) * Nat.card (Two C)) := by
  have h := t.2 w ne sq R sep A offset ok
  have step (n : ℕ) (hn : 1 + r₁ + r₂ + S.card ≤ n) :=
    h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hn))
  exact ⟨h, step _ (by omega), fun _ => step _ (by omega),
    fun _ => step _ (by omega), fun _ _ => step _ (by omega)⟩

/-- No quartic object is required in the singleton branch. -/
theorem majorant (h c : ℕ) (B : ℝ) (bound : h ≠ 1 → (h : ℝ) ≤ c * B) :
    (h : ℝ) ≤ max 1 (c * B) := by
  by_cases e : h = 1
  · simp [e]
  · exact (bound e).trans (le_max_right _ _)

namespace Fixture

abbrev F := ℤˣ × ℤˣ
abbrev M := ℚˣ × ℤˣ
def w : F := (-1, 1)
def two : ℚˣ := Units.mk0 2 (by norm_num)
def q : ℚˣ →* M where
  toFun b := (b, 1)
  map_one' := rfl
  map_mul' _ _ := by simp

def m (i : F) : ℚˣ := if i.2 = 1 then 1 else two

def roster : Roster F F M w where
  point _ := True
  δ := 1
  a := id
  p := id
  y _ := 1
  legal _ := trivial
  twist _ := by simp
  mark i _ := ((m i)⁻¹, i.2)

theorem pair_test (i j : F) : SamePair w i j ↔ i.2 = j.2 := by
  constructor
  · rintro (rfl | rfl) <;> simp [w]
  · intro e
    rcases Int.units_eq_one_or i.1 with hi | hi <;>
      rcases Int.units_eq_one_or j.1 with hj | hj
    · exact Or.inl (Prod.ext (hi.trans hj.symm) e)
    · exact Or.inr (Prod.ext (by simp [w, hi, hj]) (by simp [w, e]))
    · exact Or.inr (Prod.ext (by simp [w, hi, hj]) (by simp [w, e]))
    · exact Or.inl (Prod.ext (hi.trans hj.symm) e)

theorem legal : w ≠ 1 ∧ w ^ 2 = 1 ∧ Projective roster q ∧
    (∀ i, 0 < (m i : ℚ)) ∧ m (1, 1) ≠ m (1, -1) ∧
    (∀ i, Adjusted roster q m i = (1, i.2)) ∧
    (∀ (D : Type) [CommGroup D] (v : M →* D),
      (∀ a b : D, a ^ 2 = b ^ 2 → a = b) →
      ∀ i, v (Adjusted roster q m i) = 1) := by
  have adj (i : F) : Adjusted roster q m i = (1, i.2) := by
    apply Prod.ext <;> simp [Adjusted, q, Roster.θ, roster]
  refine ⟨by decide, by decide, ?_, ?_, ?_, adj, ?_⟩
  · intro i j b x h
    apply (pair_test i j).mpr
    have e := congrArg Prod.snd h
    rcases Int.units_eq_one_or x.2 with hx | hx <;>
      simpa [q, roster, Roster.θ, hx] using e
  · intro i
    unfold m
    split <;> norm_num [two]
  · intro e
    have h := congrArg (fun b : ℚˣ => (b : ℚ)) e
    norm_num [m, two] at h
  · intro D _ v uniq i
    apply uniq
    rw [← map_pow, adj, one_pow]
    have h : ((1, i.2) : M) ^ 2 = 1 := by
      rcases Int.units_eq_one_or i.2 with hi | hi <;> simp [hi]
    rw [h, map_one]

/-- A genuine two-pair transversal and a free sign on a four-element model.
The second projection is the quotient and the induced sign on it is trivial. -/
theorem signTest :
    (∀ i : F, ∃! j : F, j.1 = 1 ∧ SamePair w i j) ∧
    (¬ SamePair w (1, 1) (1, -1)) ∧
    (∀ z : F, w * z ≠ z) ∧
    (∀ z : F, (w * z).2 = z.2) ∧
    (∀ z t : F, z.2 = t.2 ↔ z = t ∨ z = w * t) := by
  refine ⟨?_, by rw [pair_test]; decide, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(1, i.2), ⟨rfl, (pair_test _ _).mpr rfl⟩, ?_⟩
    exact fun j hj => Prod.ext hj.1 ((pair_test _ _).mp hj.2).symm
  · exact fun _ h => legal.1 (mul_right_cancel (h.trans (one_mul _).symm))
  · intro z
    simp [w]
  · intro z t
    rw [← pair_test, SamePair, mul_comm t w]

theorem boundary :
    ((-1 : ℤˣ) ≠ 1 ∧ (-1 : ℤˣ) ^ 2 = 1 ∧ ∀ i : ℤˣ, i * (-1) ≠ i) ∧
    (∀ i : ℤˣ, i * 1 = i) ∧
    (¬ ∃ u : Unit, u ≠ 1) ∧
    ((1 : ℝ) ≤ max 1 ((16 : ℝ) * 0)) ∧ ¬ ((1 : ℝ) ≤ 16 * 0) := by
  refine ⟨⟨by decide, by decide, ?_⟩, mul_one, ?_, ?_, ?_⟩
  · intro i h
    exact (by decide : (-1 : ℤˣ) ≠ 1) (mul_left_cancel (h.trans (mul_one _).symm))
  · rintro ⟨u, hu⟩
    exact hu (Subsingleton.elim _ _)
  · have h := majorant 1 16 0 (by simp)
    norm_num at h ⊢
  · norm_num

/-- Ordinary square separation is insufficient. A negative rational ratio
and unequal positive corrections actually collapse the two signed classes. -/
def bad : Roster F F ℚˣ w where
  point _ := True
  δ := 1
  a := id
  p := id
  y _ := 1
  legal _ := trivial
  twist _ := by simp
  mark i _ := if i.2 = 1 then 1 else -two

def n (i : F) : ℚˣ := if i.2 = 1 then two else 1

theorem near : Ordinary bad ∧ ¬ Projective bad (MonoidHom.id ℚˣ) ∧
    bad.θ (1, -1) = -two * bad.θ (1, 1) ∧ (∀ i, 0 < (n i : ℚ)) ∧
    Adjusted bad (MonoidHom.id ℚˣ) n (1, -1) =
      (-1) * Adjusted bad (MonoidHom.id ℚˣ) n (1, 1) := by
  refine ⟨?_, ?_, by norm_num [Roster.θ, bad], ?_, by norm_num [Adjusted, Roster.θ, bad, n]⟩
  · intro i j x h
    apply (pair_test i j).mpr
    have e := congrArg (fun u : ℚˣ => (u : ℚ)) h
    have pos : 0 < (x : ℚ) ^ 2 := sq_pos_of_ne_zero x.ne_zero
    rcases Int.units_eq_one_or i.2 with hi | hi <;>
      rcases Int.units_eq_one_or j.2 with hj | hj <;>
      norm_num [Roster.θ, bad, hi, hj, two] at e ⊢ <;> linarith
  · intro h
    have e := h (1, -1) (1, 1) (-two) 1 (by norm_num [Roster.θ, bad])
    rw [pair_test] at e
    exact (by decide : (-1 : ℤˣ) ≠ 1) e
  · intro i
    unfold n
    split <;> norm_num [two]

end Fixture
end Sign76
