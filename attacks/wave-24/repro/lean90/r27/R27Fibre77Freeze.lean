import R27Model58

noncomputable section
namespace R27Fibre77Freeze
open Row27 PolynomialValues.Arithmetic.Deduction.BinaryValues
set_option maxHeartbeats 1200000

/-- The existential base and level are both inside the signed sector prefix. -/
def Target : Prop :=
  ∀ (s t : ℝ) (f : BinaryPolynomial), s < t → 2 < f.totalDegree →
    (∀ z : Plane, ∃ a : ℤ, Row27.value (liftRat f) z = (a : ℝ)) →
    ¬BddBelow (Set.range (integerEvaluation f)) →
    ¬SingleParameter (cone s t) (Row27.value (liftRat f)) → ArcPair s t (liftRat f) →
    ∃ (G : Seat58.Base) (r : ℕ), Nonempty (Seat58.Fibre G f r)

theorem exactType : Target = Seat58.Construction := rfl

theorem construction (h : Target) : Seat58.Construction := h

theorem consumer (h : Target) : Row27.CoverArithmetic :=
  Seat58.covers (construction h)

theorem original (h : Target) (p : PencilArithmetic) (tv : TVSpec) :
    PolynomialValues.Statement := Row27.fromSpec tv p (consumer h)

/- Local controls. These finite examples make no assertion of sector reachability. -/
def bad (i : Fin 3) : Set ℕ := {i.val}
def later (n : ℕ) (i : Fin 3) : Set ℕ := bad i ∪ Set.Iic n
def avoids (b : Fin 3 → Set ℕ) (r : ℕ) : Prop := ∀ i, r ∉ b i

theorem finite :
    (∀ i, (bad i).Nonempty ∧ (bad i).Finite) ∧
    (∀ i, (later 3 i).Nonempty ∧ (later 3 i).Finite) := by
  constructor
  · exact fun i => ⟨⟨i.val,rfl⟩,Set.finite_singleton _⟩
  exact fun i => ⟨⟨i.val,Or.inl rfl⟩,(Set.finite_singleton _).union (Set.finite_Iic 3)⟩

theorem legal :
    avoids bad 3 ∧ avoids (later 3) 4 ∧ 3 < (4 : ℕ) ∧ avoids bad 4 := by
  refine ⟨?_,?_,by decide,?_⟩
  · intro i
    change 3 ≠ i.val
    omega
  · intro i h
    rcases h with h | h
    · change 4 = i.val at h
      omega
    exact (by decide : ¬ (4 : ℕ) ≤ 3) h
  intro i
  change 4 ≠ i.val
  omega

theorem near : ¬ avoids bad 2 ∧ ¬ avoids (later 3) 2 :=
  ⟨fun ok => ok 2 rfl,fun ok => ok 2 (Or.inl rfl)⟩

theorem boundary :
    avoids bad 3 ∧ 3 ≤ (3 : ℕ) ∧ ¬ (3 : ℕ) < 3 ∧ ¬ avoids (later 3) 3 ∧
    avoids (later 3) (3+1) :=
  ⟨legal.1,le_rfl,lt_irrefl _,fun ok => ok 0 (Or.inr (Set.mem_Iic.mpr (le_refl 3))),legal.2.1⟩

/-- Membership in the image of the localization of ℤ at the prime p.
The same nonzero value 6 - 4 = 2 is tested at p = 3 and p = 2. -/
def atPrime (p : ℤ) (x : ℚ) : Prop :=
  ∃ a b : ℤ, ¬ p ∣ b ∧ (b : ℚ) * x = (a : ℚ)

def indexPrime (i : Fin 2) : ℤ := if i = 0 then 3 else 2
def level (_ : Fin 2) : ℕ := 4
def equation (i : Fin 2) : ℚ := 6 - (level i : ℚ)
def inverseOK (i : Fin 2) : Prop := atPrime (indexPrime i) (equation i)⁻¹

theorem ringLegal : equation 0 ≠ 0 ∧ inverseOK 0 := by
  refine ⟨by norm_num [equation,level],1,2,?_,?_⟩
  · norm_num [indexPrime]
  norm_num [equation,level]

theorem ringNear : equation 1 ≠ 0 ∧ (2 : ℤ) ∣ 2 ∧ ¬ (2 : ℤ)^2 ∣ 2 ∧ ¬ inverseOK 1 := by
  refine ⟨by norm_num [equation,level],dvd_refl _,by norm_num,?_⟩
  rintro ⟨a,b,nb,h⟩
  have e : (b : ℚ) * (2 : ℚ)⁻¹ = (a : ℚ) := by
    norm_num [equation,level] at h ⊢
    exact h
  have eq : (b : ℚ) = 2 * (a : ℚ) := by linarith
  have integral : b = 2 * a := by exact_mod_cast eq
  have nd : ¬ (2 : ℤ) ∣ b := by simpa [indexPrime] using nb
  exact nd ⟨a,integral⟩

theorem mismatch :
    level 0 = level 1 ∧ equation 0 = equation 1 ∧ inverseOK 0 ∧ ¬ inverseOK 1 ∧
    ¬ (∀ i, inverseOK i) :=
  ⟨rfl,rfl,ringLegal.2,ringNear.2.2.2,fun all => ringNear.2.2.2 (all 1)⟩

end R27Fibre77Freeze
end
