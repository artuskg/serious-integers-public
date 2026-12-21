import R09Primitive76

set_option autoImplicit false
namespace Primitive76

theorem application (g h : Row) (K : ℕ → Table) (b : ℕ → ℤ) (H : Family g h K b) :
    Output b :=
  consumer vanish g h K b H

/-- A single squarefree product realizes every bit. For positive indices the
    corrected exponents are also nonnegative by the input integrality. -/
def Corrected (K : ℕ → Table) (b : ℕ → ℤ) : Prop :=
  ∃ (S : Finset ℕ) (m : ℕ), (∀ l, l ∈ S ↔ l.Prime ∧ b l = 1) ∧
    m = ∏ l ∈ S, l ∧ Squarefree m ∧ (m = 1 ∨ m = 2) ∧
    ∀ l : ℕ, l.Prime → (m.factorization l : ℤ) = b l ∧
      ∀ e d v, K l e d v → (v+d+e*(m.factorization l : ℤ))%2 = 0 ∧
        (0 ≤ e → 0 ≤ v+d+e*(m.factorization l : ℤ))

theorem strongest (g h : Row) (K : ℕ → Table) (b : ℕ → ℤ) (H : Family g h K b) :
    Output b ∧ Corrected K b := by
  have out := application g h K b H
  refine ⟨out, ?_⟩
  obtain ⟨S,m,supp,prod,sf,small⟩ := out.2
  refine ⟨S,m,supp,prod,sf,small,?_⟩
  intro l hl
  obtain ⟨_,intg,law⟩ := H.2.2 l hl
  have exp : (m.factorization l : ℤ) = b l := by
    rw [prod, Nat.factorization_prod_apply (fun x hx => ((supp x).mp hx).1.ne_zero)]
    by_cases mem : l ∈ S
    · rw [Finset.sum_eq_single l, hl.factorization_self, ((supp l).mp mem).2, Int.natCast_one]
      · intro x hx ne
        simp [((supp x).mp hx).1.factorization, ne]
      · exact fun no => (no mem).elim
    · have zero : b l = 0 := law.1.resolve_right (fun one => mem ((supp l).mpr ⟨hl,one⟩))
      rw [Finset.sum_eq_zero, Int.natCast_zero, zero]
      intro x hx
      have ne : x ≠ l := by rintro rfl; contradiction
      simp [((supp x).mp hx).1.factorization, ne]
  refine ⟨exp, ?_⟩
  intro e d v hp
  have parity := law.2 e d v hp
  have nn := intg e d v hp
  rw [exp]
  rcases law.1 with hb | hb <;> rw [hb] at parity ⊢ <;>
    simp only [mul_zero, mul_one] at parity ⊢ <;> omega

theorem sampleApplication : Output sampleBit ∧ Corrected sampleTable sampleBit :=
  strongest legalRow otherRow sampleTable sampleBit legal

end Primitive76
