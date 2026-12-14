import row19_core.Common
import row19_core.Marks
import row19_core.Cover
import row19_core.Descent

/-!
# Row 19, finite core

The only archive proof input to the descent is a binder. The final theorem makes explicit
the outstanding certificate-existence problem on the precise archive domain.
-/

open Finset ErdosSzemeredi.AbcStatement
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm
open scoped Classical Pointwise
noncomputable section
namespace Row19

def Certificate {F : Type} [Field F] (A C : Finset F) (N n : ℕ) : Prop :=
  ∃ (s M : ℕ) (ν : F → Fin s → ℤ) (pop : Fin s → Finset ℤ)
    (marks plus : Fin s → F → Finset ℤ) (r : F → ℕ),
    0 < s ∧
    (∀ i, #(pop i) ≤ 8*s*(2*(n+1))^2*M^2) ∧ (∀ i x, x ∈ A → #(plus i x) ≤ M) ∧
    (∀ i, 4*s * #{x ∈ A | ¬ ∃ j ∈ pop i, j ∈ marks i x} < #A) ∧
    (∀ x ∈ A, ∀ z ∈ C, ∀ y ∈ A, ∀ w ∈ C, x*z = y*w →
      ∀ i, ∀ j ∈ marks i y, ∃ k ∈ plus i x, ν w i = ν z i + k - j) ∧
    (∀ z ∈ C, ∀ i, #(compatibleBin A C ν z i) ≤ r z) ∧
    8 * (((8*s*(2*(n+1))^2*M^3)^s * ∑ z ∈ C, r z : ℕ) : ℝ) ≤
      #C * (N : ℝ)^(1 / ((n : ℝ)+1))

def Supply : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F],
    Module.finrank ℚ F ≤ d → ∀ (A B C : Finset F) (N : ℕ),
    A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → tower 9 (10^9 * (n+1)^2 + d) ≤ N →
    (#(A+B) : ℝ) ≤ (#A * #B : ℝ) * (N : ℝ)^(-(1 / (n+1) : ℝ)) →
    Certificate A C N n

theorem threeSets_of_supply : Supply → ThreeSets := by
  intro h d n F _ _ hd A B C N ha hb hc za zc hA hB hC hN
  by_cases hs : (#A * #B : ℝ) * (N : ℝ)^(-(1 / (n+1) : ℝ)) < #(A+B)
  · exact Or.inl hs
  obtain ⟨s,M,ν,pop,marks,plus,r,hs',hp,hplus,hfew,hshift,hr,price⟩ :=
    h d n F hd A B C N ha hb hc za zc hA hB hC hN (le_of_not_gt hs)
  exact Or.inr (marks_decoder (h := 2*(n+1)) hc zc hs' ν pop marks plus hp hplus hfew hshift r
    hr price ((card_pos.mpr hc).trans_le hC)).1

theorem statement_of_supply : Supply → ErdosSzemeredi.Statement :=
  fun h => statement_iff_threeSets.mpr (threeSets_of_supply h)
end Row19
