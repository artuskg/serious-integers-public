import R09CubicSig88

open scoped NumberField Classical
open NumberField R09Trace80
namespace R09CubicSig88

theorem atReal (F : Type) [Field F] [NumberField F] (hc : Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3)
    (δ : F) (I : FI F) (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (σ : F) (hs : FiniteUnramified σ) :
    S σ = ∅ ∨ ∃ x y : F →ₐ[ℚ] ℝ, x ≠ y ∧ S σ = {x,y} ∧ Opp δ x y :=
  (result F hc δ I hd hi).1 σ hs

theorem atDegree (F : Type) [Field F] [NumberField F] (hc : Module.finrank ℚ F ≤ 3)
    (δ : F) (I : FI F) (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (σ : F) (hs : FiniteUnramified σ) :
    S σ = ∅ ∨ ∃ x y : F →ₐ[ℚ] ℝ, x ≠ y ∧ S σ = {x,y} ∧ Opp δ x y :=
  (byDegree F hc δ I hd hi).1 σ hs

theorem atAdjustment (F : Type) [Field F] [NumberField F] (hc : Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3)
    (δ : F) (I : FI F) (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (z : F) (B : FI F) (hz : z ≠ 0) (hb : principal z = B^2) :
    δ*z ≠ 0 ∧ principal (δ*z) * delta F = (I*B)^2 ∧
    ∀ σ : F, FiniteUnramified σ → Shape (δ*z) σ ∧
      ∀ x y : F →ₐ[ℚ] ℝ, x ≠ y → S σ = {x,y} →
        Opp δ x y ∧ Opp (δ*z) x y ∧ negatives z x = negatives z y :=
  (result F hc δ I hd hi).2.1 z B hz hb

theorem atFamily (F : Type) [Field F] [NumberField F] (hc : Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3)
    (δ : F) (I : FI F) (hd : δ ≠ 0) (hi : principal δ * delta F = I^2) :
    (∀ σ τ : F, FiniteUnramified σ → FiniteUnramified τ →
      S σ ≠ ∅ → S τ ≠ ∅ → S σ = S τ) ∧
    (FiniteUnramified (1 : F) ∧ S (1 : F) = ∅) ∧
    (EmptyFamily F ∨ Fixed δ) := by
  have h := result F hc δ I hd hi
  exact ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem atLive (F : Type) [Field F] [NumberField F] (hc : Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3)
    (δ : F) (I : FI F) (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (hl : ∃ σ : F, FiniteUnramified σ ∧ S σ ≠ ∅) :
    Fixed δ ∧ Works δ I ∧ Adjusted δ I :=
  (consumeBranches result F hc δ I hd hi).1 hl

theorem atEmpty (F : Type) [Field F] [NumberField F] (hc : Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3)
    (δ : F) (I : FI F) (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (he : EmptyFamily F) (z : F) (B : FI F) (hz : z ≠ 0) (hb : principal z = B^2)
    (hm : Mixed (δ*z)) :
    (δ*z) ≠ 0 ∧ principal (δ*z) * delta F = (I*B)^2 ∧ Mixed (δ*z) ∧
      ∀ τ : F, FiniteUnramified τ → Mixed ((δ*z)*τ) :=
  (consumeBranches result F hc δ I hd hi).2.1 he z B hz hb hm

theorem atPatterns (F : Type) [Field F] [NumberField F] (hc : Fintype.card (F →ₐ[ℚ] ℝ) = 3)
    (δ : F) (I : FI F) (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (he : EmptyFamily F) (hp : Patterns F) : Supply δ ∧ Adjusted δ I :=
  (consumeBranches result F hc.le δ I hd hi).2.2.1 he hc hp

theorem simultaneous (F : Type) [Field F] [NumberField F] (hc : Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3)
    (δ : F) (I : FI F) (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (he : EmptyFamily F → Supply δ) :
    ∃ (z : F) (B : FI F), z ≠ 0 ∧ principal z = B^2 ∧
      ∃ (δ' : F) (J : FI F), δ' = δ*z ∧ J = I*B ∧ δ' ≠ 0 ∧
        principal δ' * delta F = J^2 ∧ Mixed δ' ∧
        ∀ τ : F, FiniteUnramified τ → Mixed (δ'*τ) :=
  consumeOne result F hc δ I hd hi he

theorem whenEmptyPatterns (F : Type) [Field F] [NumberField F]
    (hc : Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3)
    (δ : F) (I : FI F) (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (he : EmptyFamily F → Fintype.card (F →ₐ[ℚ] ℝ) = 3 ∧ Patterns F) :
    Adjusted δ I :=
  (consumeBranches result F hc δ I hd hi).2.2.2.2 he

theorem atRational : Conclusion (1 : ℚ) 1 ∧ Shape (1 : ℚ) 1 ∧
    4 ∣ negativeSum (negatives (1 : ℚ)) (negatives (1 : ℚ)) :=
  ⟨ratConsumer result,
    atDegree ℚ ratControl.2.1 1 1 R09Field85.unitInput.1 R09Field85.unitInput.2.2
      1 R09Field85.splitOne.1,
    (R09Field85.atPairing ℚ 1 1 1 R09Field85.splitOne.1 R09Field85.unitInput.1
      R09Field85.unitInput.2.2).2.2⟩

/-- At one real place the omitted existence guard would give a false field assertion. -/
theorem rationalBoundary : EmptyFamily ℚ ∧ ¬ Supply (1 : ℚ) ∧ ¬ Adjusted (1 : ℚ) 1 := by
  have hn (a : ℚ) : ¬ Mixed a := by
    rintro ⟨x,y,h,_⟩
    exact h (Subsingleton.elim x y)
  refine ⟨?_,?_,?_⟩
  · intro τ ht
    rcases atRational.1.1 τ ht with h | ⟨x,y,h,_⟩
    · exact h
    · exact (h (Subsingleton.elim x y)).elim
  · rintro ⟨_,_,_,_,h⟩
    exact hn _ h
  · rintro ⟨_,_,_,_,a,_,_,_,h⟩
    exact hn a h.2.2.1

end R09CubicSig88

set_option pp.explicit true
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 4000000
#check @R09CubicSig88.atReal
#print R09CubicSig88.atReal
#print axioms R09CubicSig88.atReal
#check @R09CubicSig88.atDegree
#print R09CubicSig88.atDegree
#print axioms R09CubicSig88.atDegree
#check @R09CubicSig88.atAdjustment
#print R09CubicSig88.atAdjustment
#print axioms R09CubicSig88.atAdjustment
#check @R09CubicSig88.atFamily
#print R09CubicSig88.atFamily
#print axioms R09CubicSig88.atFamily
#check @R09CubicSig88.atLive
#print R09CubicSig88.atLive
#print axioms R09CubicSig88.atLive
#check @R09CubicSig88.atEmpty
#print R09CubicSig88.atEmpty
#print axioms R09CubicSig88.atEmpty
#check @R09CubicSig88.atPatterns
#print R09CubicSig88.atPatterns
#print axioms R09CubicSig88.atPatterns
#check @R09CubicSig88.simultaneous
#print R09CubicSig88.simultaneous
#print axioms R09CubicSig88.simultaneous
#check @R09CubicSig88.whenEmptyPatterns
#print R09CubicSig88.whenEmptyPatterns
#print axioms R09CubicSig88.whenEmptyPatterns
#check @R09CubicSig88.atRational
#print R09CubicSig88.atRational
#print axioms R09CubicSig88.atRational
#check @R09CubicSig88.rationalBoundary
#print R09CubicSig88.rationalBoundary
#print axioms R09CubicSig88.rationalBoundary
