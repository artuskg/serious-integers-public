import R09Quartic88

open scoped NumberField Matrix BigOperators
open NumberField R09Trace80
namespace R09Quartic88

theorem identityOnTriples (p q A : Fin 3 → ℝ)
    (hp : (∑ i, p i) = 0) (hq : (∑ i, q i) = 0) (ha : ∀ i, A i ^ 2 = p i * q i) :
    (∑ j, V A j) = 0 ∧ (∏ j, V A j) = (p 0 * q 1 - p 1 * q 0) ^ 2 :=
  consumePolynomial result p q A hp hq ha

theorem countsOnFour (x : Fin 4 → ℝ) (hn : ∀ j, x j ≠ 0)
    (hz : (∑ j, x j) = 0) (hp : 0 < (∏ j, x j)) :
    (Finset.univ.filter fun j => 0 < x j).card = 2 ∧
    (Finset.univ.filter fun j => x j < 0).card = 2 :=
  consumeBalance result x hn hz hp

theorem applied (K : Type) [Field K] [NumberField K]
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
  consume result K hd e β I hb hi p q A c hp hq ha hc he

theorem baseSigns (K : Type) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 4) (e : Fin 4 ≃ (K →ₐ[ℚ] ℝ)) (β : K) (I : FI K)
    (hb : β ≠ 0) (hi : principal β * delta K = I ^ 2)
    (p q A : Fin 3 → ℝ) (c : ℝ) (hp : (∑ i, p i) = 0) (hq : (∑ i, q i) = 0)
    (ha : ∀ i, A i ^ 2 = p i * q i) (hc : 0 < c) (he : ∀ j, (e j) β = c * V A j) :
    (∀ j, V A j ≠ 0) ∧ 0 < (∏ j, V A j) ∧ p 0 * q 1 - p 1 * q 0 ≠ 0 ∧
    ((Finset.univ.filter fun j => 0 < V A j).card = 2 ∧
      (Finset.univ.filter fun j => V A j < 0).card = 2) ∧
    ((Finset.univ.filter fun τ : K →ₐ[ℚ] ℝ => 0 < τ β).card = 2 ∧
      (Finset.univ.filter fun τ : K →ₐ[ℚ] ℝ => τ β < 0).card = 2) ∧
    sig (negatives β) = 0 := by
  obtain ⟨n,h,d,v,g,z,_⟩ := applied K hd e β I hb hi p q A c hp hq ha hc he
  exact ⟨n,h,d,v,g,z⟩

theorem twistSigns (K : Type) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 4) (e : Fin 4 ≃ (K →ₐ[ℚ] ℝ)) (β : K) (I : FI K)
    (hb : β ≠ 0) (hi : principal β * delta K = I ^ 2)
    (p q A : Fin 3 → ℝ) (c : ℝ) (hp : (∑ i, p i) = 0) (hq : (∑ i, q i) = 0)
    (ha : ∀ i, A i ^ 2 = p i * q i) (hc : 0 < c) (he : ∀ j, (e j) β = c * V A j)
    (σ : K) (hs : FiniteUnramified σ) :
      σ ≠ 0 ∧ IsSquare (Algebra.norm ℚ σ) ∧ 4 ∣ negativeSum (negatives β) (negatives σ) ∧
      sig (negatives (β * σ)) = 0 ∧
      ((Finset.univ.filter fun τ : K →ₐ[ℚ] ℝ => 0 < τ (β * σ)).card = 2 ∧
       (Finset.univ.filter fun τ : K →ₐ[ℚ] ℝ => τ (β * σ) < 0).card = 2) :=
  (applied K hd e β I hb hi p q A c hp hq ha hc he).2.2.2.2.2.2 σ hs

end R09Quartic88
