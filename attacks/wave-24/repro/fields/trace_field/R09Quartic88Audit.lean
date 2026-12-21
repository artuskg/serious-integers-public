import R09Quartic88Apply

open scoped NumberField Matrix BigOperators
open NumberField R09Trace80
namespace R09Quartic88

theorem exactPolynomial :
  ∀ (p q A : Fin 3 → ℝ), (∑ i, p i) = 0 → (∑ i, q i) = 0 →
    (∀ i, A i ^ 2 = p i * q i) →
    (∑ j, V A j) = 0 ∧ (∏ j, V A j) = (p 0 * q 1 - p 1 * q 0) ^ 2 := polynomial

theorem exactBalance :
  ∀ (x : Fin 4 → ℝ), (∀ j, x j ≠ 0) → (∑ j, x j) = 0 → 0 < (∏ j, x j) → Counts x := balance

theorem exactMarked :
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 4 →
    ∀ (e : Fin 4 ≃ (K →ₐ[ℚ] ℝ)) (β : K) (I : FI K), β ≠ 0 →
      principal β * delta K = I ^ 2 →
      ∀ (p q A : Fin 3 → ℝ) (c : ℝ), (∑ i, p i) = 0 → (∑ i, q i) = 0 →
        (∀ i, A i ^ 2 = p i * q i) → 0 < c → (∀ j, (e j) β = c * V A j) →
        (∀ j, V A j ≠ 0) ∧ 0 < (∏ j, V A j) ∧ p 0 * q 1 - p 1 * q 0 ≠ 0 ∧
        Counts (V A) ∧ Counts (fun τ : K →ₐ[ℚ] ℝ => τ β) ∧ sig (negatives β) = 0 ∧
        ∀ σ : K, FiniteUnramified σ →
          σ ≠ 0 ∧ IsSquare (Algebra.norm ℚ σ) ∧
          4 ∣ negativeSum (negatives β) (negatives σ) ∧
          sig (negatives (β * σ)) = 0 ∧ Counts (fun τ : K →ₐ[ℚ] ℝ => τ (β * σ)) := marked

theorem exactTarget : PolynomialGoal ∧ BalanceGoal ∧ MarkedGoal := result

theorem exactApplied (K : Type) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 4) (e : Fin 4 ≃ (K →ₐ[ℚ] ℝ)) (β : K) (I : FI K)
    (hb : β ≠ 0) (hi : principal β * delta K = I ^ 2)
    (p q A : Fin 3 → ℝ) (c : ℝ) (hp : (∑ i, p i) = 0) (hq : (∑ i, q i) = 0)
    (ha : ∀ i, A i ^ 2 = p i * q i) (hc : 0 < c) (he : ∀ j, (e j) β = c * V A j) :
    (∀ j, V A j ≠ 0) ∧ 0 < (∏ j, V A j) ∧ p 0 * q 1 - p 1 * q 0 ≠ 0 ∧
    ((Finset.univ.filter fun j => 0 < V A j).card = 2 ∧
      (Finset.univ.filter fun j => V A j < 0).card = 2) ∧
    ((Finset.univ.filter fun τ : K →ₐ[ℚ] ℝ => 0 < τ β).card = 2 ∧
      (Finset.univ.filter fun τ : K →ₐ[ℚ] ℝ => τ β < 0).card = 2) ∧
    sig (negatives β) = 0 ∧
    ∀ σ : K, FiniteUnramified σ →
      σ ≠ 0 ∧ IsSquare (Algebra.norm ℚ σ) ∧ 4 ∣ negativeSum (negatives β) (negatives σ) ∧
      sig (negatives (β * σ)) = 0 ∧
      ((Finset.univ.filter fun τ : K →ₐ[ℚ] ℝ => 0 < τ (β * σ)).card = 2 ∧
       (Finset.univ.filter fun τ : K →ₐ[ℚ] ℝ => τ (β * σ) < 0).card = 2) :=
  applied K hd e β I hb hi p q A c hp hq ha hc he

end R09Quartic88

set_option pp.explicit true
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 8000000
set_option maxRecDepth 12000
#check @R09Quartic88.V
#print R09Quartic88.V
#print axioms R09Quartic88.V
#check @R09Quartic88.Counts
#print R09Quartic88.Counts
#print axioms R09Quartic88.Counts
#check @R09Quartic88.PolynomialGoal
#print R09Quartic88.PolynomialGoal
#print axioms R09Quartic88.PolynomialGoal
#check @R09Quartic88.BalanceGoal
#print R09Quartic88.BalanceGoal
#print axioms R09Quartic88.BalanceGoal
#check @R09Quartic88.MarkedGoal
#print R09Quartic88.MarkedGoal
#print axioms R09Quartic88.MarkedGoal
#check @R09Quartic88.Target
#print R09Quartic88.Target
#print axioms R09Quartic88.Target
#check @R09Quartic88.consumePolynomial
#print R09Quartic88.consumePolynomial
#print axioms R09Quartic88.consumePolynomial
#check @R09Quartic88.consumeBalance
#print R09Quartic88.consumeBalance
#print axioms R09Quartic88.consumeBalance
#check @R09Quartic88.consume
#print R09Quartic88.consume
#print axioms R09Quartic88.consume
#check @R09Quartic88.p₀
#print R09Quartic88.p₀
#print axioms R09Quartic88.p₀
#check @R09Quartic88.q₀
#print R09Quartic88.q₀
#print axioms R09Quartic88.q₀
#check @R09Quartic88.good
#print R09Quartic88.good
#print axioms R09Quartic88.good
#check @R09Quartic88.degenerate
#print R09Quartic88.degenerate
#print axioms R09Quartic88.degenerate
#check @R09Quartic88.firstFalsifier
#print R09Quartic88.firstFalsifier
#print axioms R09Quartic88.firstFalsifier
#check @R09Quartic88.positiveScale
#print R09Quartic88.positiveScale
#print axioms R09Quartic88.positiveScale
#check @R09Quartic88.singular
#print R09Quartic88.singular
#print axioms R09Quartic88.singular
#check @R09Quartic88.excludeSingular
#print R09Quartic88.excludeSingular
#print axioms R09Quartic88.excludeSingular
#check @R09Quartic88.negativeProduct
#print R09Quartic88.negativeProduct
#print axioms R09Quartic88.negativeProduct
#check @R09Quartic88.allPositive
#print R09Quartic88.allPositive
#print axioms R09Quartic88.allPositive
#check @R09Quartic88.modulusFour
#print R09Quartic88.modulusFour
#print axioms R09Quartic88.modulusFour
#check @R09Quartic88.finiteTwist
#print R09Quartic88.finiteTwist
#print axioms R09Quartic88.finiteTwist
#check @R09Quartic88.splitUnit
#print R09Quartic88.splitUnit
#print axioms R09Quartic88.splitUnit
#check @R09Quartic88.fourSums
#print R09Quartic88.fourSums
#print axioms R09Quartic88.fourSums
#check @R09Quartic88.polynomial
#print R09Quartic88.polynomial
#print axioms R09Quartic88.polynomial
#check @R09Quartic88.balance
#print R09Quartic88.balance
#print axioms R09Quartic88.balance
#check @R09Quartic88.transport
#print R09Quartic88.transport
#print axioms R09Quartic88.transport
#check @R09Quartic88.signCard
#print R09Quartic88.signCard
#print axioms R09Quartic88.signCard
#check @R09Quartic88.strictIff
#print R09Quartic88.strictIff
#print axioms R09Quartic88.strictIff
#check @R09Quartic88.marked
#print R09Quartic88.marked
#print axioms R09Quartic88.marked
#check @R09Quartic88.result
#print R09Quartic88.result
#print axioms R09Quartic88.result
#check @R09Quartic88.identityOnTriples
#print R09Quartic88.identityOnTriples
#print axioms R09Quartic88.identityOnTriples
#check @R09Quartic88.countsOnFour
#print R09Quartic88.countsOnFour
#print axioms R09Quartic88.countsOnFour
#check @R09Quartic88.applied
#print R09Quartic88.applied
#print axioms R09Quartic88.applied
#check @R09Quartic88.baseSigns
#print R09Quartic88.baseSigns
#print axioms R09Quartic88.baseSigns
#check @R09Quartic88.twistSigns
#print R09Quartic88.twistSigns
#print axioms R09Quartic88.twistSigns
#check @R09Quartic88.exactPolynomial
#print R09Quartic88.exactPolynomial
#print axioms R09Quartic88.exactPolynomial
#check @R09Quartic88.exactBalance
#print R09Quartic88.exactBalance
#print axioms R09Quartic88.exactBalance
#check @R09Quartic88.exactMarked
#print R09Quartic88.exactMarked
#print axioms R09Quartic88.exactMarked
#check @R09Quartic88.exactTarget
#print R09Quartic88.exactTarget
#print axioms R09Quartic88.exactTarget
#check @R09Quartic88.exactApplied
#print R09Quartic88.exactApplied
#print axioms R09Quartic88.exactApplied
#check @R09Field85.atDegree
#print R09Field85.atDegree
#print axioms R09Field85.atDegree
