import R09Field85Apply

open scoped NumberField Matrix BigOperators
open NumberField R09Trace80
namespace R09Quartic88

noncomputable def V (A : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![A 0 + A 1 + A 2, A 0 - A 1 - A 2, -A 0 + A 1 - A 2, -A 0 - A 1 + A 2]

def Counts {ι : Type} [Fintype ι] (x : ι → ℝ) : Prop :=
  (Finset.univ.filter fun i => 0 < x i).card = 2 ∧
  (Finset.univ.filter fun i => x i < 0).card = 2

def PolynomialGoal : Prop :=
  ∀ (p q A : Fin 3 → ℝ), (∑ i, p i) = 0 → (∑ i, q i) = 0 →
    (∀ i, A i ^ 2 = p i * q i) →
    (∑ j, V A j) = 0 ∧ (∏ j, V A j) = (p 0 * q 1 - p 1 * q 0) ^ 2

def BalanceGoal : Prop :=
  ∀ (x : Fin 4 → ℝ), (∀ j, x j ≠ 0) → (∑ j, x j) = 0 → 0 < (∏ j, x j) → Counts x

def MarkedGoal : Prop :=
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
          sig (negatives (β * σ)) = 0 ∧ Counts (fun τ : K →ₐ[ℚ] ℝ => τ (β * σ))

def Target : Prop := PolynomialGoal ∧ BalanceGoal ∧ MarkedGoal

theorem consumePolynomial (h : Target) (p q A : Fin 3 → ℝ)
    (hp : (∑ i, p i) = 0) (hq : (∑ i, q i) = 0) (ha : ∀ i, A i ^ 2 = p i * q i) :
    (∑ j, V A j) = 0 ∧ (∏ j, V A j) = (p 0 * q 1 - p 1 * q 0) ^ 2 :=
  h.1 p q A hp hq ha

theorem consumeBalance (h : Target) (x : Fin 4 → ℝ) (hn : ∀ j, x j ≠ 0)
    (hz : (∑ j, x j) = 0) (hp : 0 < (∏ j, x j)) :
    (Finset.univ.filter fun j => 0 < x j).card = 2 ∧
    (Finset.univ.filter fun j => x j < 0).card = 2 := h.2.1 x hn hz hp

theorem consume (h : Target) (K : Type) [Field K] [NumberField K]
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
  h.2.2 K hd e β I hb hi p q A c hp hq ha hc he

noncomputable def p₀ : Fin 3 → ℝ := ![1,2,-3]
noncomputable def q₀ : Fin 3 → ℝ := ![25,2,-27]
noncomputable def good : Fin 3 → ℝ := ![5,2,9]
noncomputable def degenerate : Fin 3 → ℝ := ![1,2,3]

theorem firstFalsifier :
    (∑ i, p₀ i) = 0 ∧ (∑ i, q₀ i) = 0 ∧ (∀ i, good i ^ 2 = p₀ i * q₀ i) ∧
    V good = ![16,-6,-12,2] ∧ (∑ j, V good j) = 0 ∧
    (∏ j, V good j) = 2304 ∧ p₀ 0 * q₀ 1 - p₀ 1 * q₀ 0 = -48 ∧
    (∀ j, V good j ≠ 0) ∧ Counts (V good) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [p₀, Fin.sum_univ_succ]
  · norm_num [q₀, Fin.sum_univ_succ]
  · intro i; fin_cases i <;> norm_num [good,p₀,q₀]
  · funext i; fin_cases i <;> norm_num [good,V]
  · norm_num [good,V,Fin.sum_univ_succ]
  · norm_num [good,V,Fin.prod_univ_succ]
  · norm_num [p₀,q₀]
  · intro j; fin_cases j <;> norm_num [good,V]
  · simp only [Counts,Finset.card_filter,Fin.sum_univ_succ]
    norm_num [good,V]

theorem positiveScale : (0 : ℝ) < 2 ∧ (2 : ℝ) ≠ 1 ∧
    (fun j => 2 * V good j) = ![32,-12,-24,4] ∧
    Counts (fun j => 2 * V good j) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · funext j; fin_cases j <;> norm_num [V,good]
  · simp only [Counts,Finset.card_filter,Fin.sum_univ_succ]
    norm_num [V,good]

theorem singular :
    (∑ i, p₀ i) = 0 ∧ (∀ i, degenerate i ^ 2 = p₀ i * p₀ i) ∧
    V degenerate = ![6,-4,-2,0] ∧ (∑ j, V degenerate j) = 0 ∧
    (∏ j, V degenerate j) = 0 ∧ p₀ 0 * p₀ 1 - p₀ 1 * p₀ 0 = 0 ∧
    V degenerate 3 = 0 ∧ ¬ Counts (V degenerate) := by
  refine ⟨firstFalsifier.1,?_,?_,?_,?_,by norm_num [p₀],?_,?_⟩
  · intro i; fin_cases i <;> norm_num [p₀,degenerate]
  · funext j; fin_cases j <;> norm_num [V,degenerate]
  · norm_num [Fin.sum_univ_succ,V,degenerate]
  · norm_num [Fin.prod_univ_succ,V,degenerate]
  · norm_num [V,degenerate]
  · simp only [Counts,Finset.card_filter,Fin.sum_univ_succ]
    norm_num [V,degenerate]

theorem excludeSingular (K : Type) [Field K] [NumberField K]
    (e : Fin 4 ≃ (K →ₐ[ℚ] ℝ)) (β : K) (hb : β ≠ 0) (c : ℝ) :
    ¬ (∀ j, (e j) β = c * V degenerate j) := by
  intro h
  have h3 := h 3
  rw [singular.2.2.2.2.2.2.1, mul_zero] at h3
  exact hb ((e 3).injective (h3.trans (map_zero (e 3)).symm))

theorem negativeProduct :
    let x : Fin 4 → ℝ := ![3,-1,-1,-1]
    (∀ j, x j ≠ 0) ∧ (∑ j, x j) = 0 ∧ (∏ j, x j) = -3 ∧ ¬ Counts x := by
  dsimp only
  constructor
  · intro j; fin_cases j <;> norm_num
  · simp only [Counts,Finset.card_filter,Fin.sum_univ_succ]
    norm_num [Fin.prod_univ_succ]

theorem allPositive :
    let x : Fin 4 → ℝ := ![1,1,1,1]
    (∀ j, 0 < x j) ∧ (∑ j, x j) = 4 ∧ (∏ j, x j) = 1 ∧ ¬ Counts x := by
  dsimp only
  constructor
  · intro j; fin_cases j <;> norm_num
  · simp only [Counts,Finset.card_filter,Fin.sum_univ_succ]
    norm_num [Fin.prod_univ_succ]

theorem modulusFour :
    let b := R09Field85.base4
    sig b = 0 ∧ sig (twisted b b) = 4 ∧ 4 ∣ sig (twisted b b) - sig b ∧
      ¬ 8 ∣ sig (twisted b b) - sig b ∧ ¬ 4 ∣ negativeSum b b := by
  norm_num [R09Field85.base4,sig,negativeSum,twisted,line,Fin.sum_univ_succ]

theorem finiteTwist :
    let b := R09Field85.base4
    let t := R09Field85.both4
    sig b = 0 ∧ sig (twisted b t) = 0 ∧ negativeSum b t = 0 ∧ twisted b t ≠ b := by
  refine ⟨R09Field85.cancel4.1,R09Field85.cancel4.2.1,R09Field85.cancel4.2.2,?_⟩
  intro h
  have k := congrFun h 0
  change true = false at k
  contradiction

theorem splitUnit :
    FiniteUnramified (1 : ℚ) ∧ IsSquare (1 : ℚ) ∧ (1 : ℚ) ≠ 0 ∧
    principal (1 : ℚ) * delta ℚ = (1 : FI ℚ) ^ 2 ∧
    IsSquare (Algebra.norm ℚ (1 : ℚ)) ∧
    8 ∣ sig (negatives ((1 : ℚ) * 1)) - sig (negatives (1 : ℚ)) ∧
    4 ∣ negativeSum (negatives (1 : ℚ)) (negatives (1 : ℚ)) :=
  ⟨R09Field85.splitOne.1,R09Field85.splitOne.2.1,R09Field85.unitInput.1,
    R09Field85.unitInput.2.2,R09Field85.atUnit⟩

end R09Quartic88

set_option pp.explicit true
set_option pp.universes true
set_option pp.proofs true
set_option pp.maxSteps 4000000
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
