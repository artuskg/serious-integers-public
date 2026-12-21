import R09Parity76

namespace R09Parity76
noncomputable section

theorem application : Application := consumer target

theorem appliedThree :
    ∃! m, Solution {3} (Controls.table {3}) m := by
  apply application _ _ Controls.unramified.2
  intro ℓ h
  obtain rfl : ℓ = 3 := by simpa using h
  exact Controls.unramified.1

theorem appliedTwo :
    ∃! m, Solution {2} (Controls.table {2}) m := by
  apply application _ _ Controls.dyadic.1
  intro ℓ h
  obtain rfl : ℓ = 2 := by simpa using h
  exact Controls.dyadic.2.1

/-- The two local controls are compatible in a single finite family. -/
theorem appliedSix :
    (∃! m, Solution {2, 3} (Controls.table {2, 3}) m) ∧
    Solution {2, 3} (Controls.table {2, 3}) 6 := by
  have hp : ∀ ℓ ∈ ({2, 3} : Finset ℕ), Presented ℓ
      ((Controls.table {2, 3}).a ℓ) ((Controls.table {2, 3}).δ ℓ)
      ((Controls.table {2, 3}).e ℓ) := by
    intro ℓ hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact Controls.dyadic.2.1
    · exact Controls.unramified.1
  have hi : IntegralOn {2, 3} (Controls.table {2, 3}) := by
    simp [IntegralOn, Controls.table, show Nat.Prime 2 by decide, show Nat.Prime 3 by decide]
  have ha := application _ _ hi hp
  refine ⟨ha, ?_⟩
  obtain ⟨m, hm, _⟩ := ha
  have h6 : m = 6 := by
    apply Nat.eq_of_factorization_eq hm.1.ne' (by decide)
    intro ℓ
    have hprod : (6 : ℕ) = ∏ p ∈ ({2, 3} : Finset ℕ), p := by norm_num
    rw [hprod, productExponent _ (fun p h => (hi p h).1)]
    by_cases h : ℓ ∈ ({2, 3} : Finset ℕ)
    · simp only [h, ↓reduceIte]
      have hb := (hm.2.2.2.1 ℓ h).1
      have he := hb.2 false
      have hd := hb.1
      change ((if ℓ ∈ ({2, 3} : Finset ℕ) then 1 else 0 : ℤ) + 0) % 2 =
        ((1 : ℕ) : ℤ) * (m.factorization ℓ : ℤ) % 2 at he
      simp [h] at he
      omega
    · simp only [h, ↓reduceIte, hm.2.2.1 ℓ h]
  exact h6 ▸ hm

namespace Row
open Polynomial
variable {M L Ω : Type} [Field M] [Field L] [Field Ω] (r : Row M L Ω)

def cubic : Cubic M := ⟨1, -r.tr, r.pair, -r.det⟩

theorem cubicDiscr : r.cubic.discr = r.disc := by
  unfold cubic Cubic.discr disc
  ring

theorem cubicDerivative :
    ((r.cubic.toPoly.map r.i).derivative).eval r.t = r.df := by
  simp [cubic, Cubic.toPoly, Polynomial.derivative_mul, Polynomial.derivative_pow, df]
  ring

theorem cubicSplit (h : r.Good) :
    r.cubic.toPoly.map r.b =
      (X - C (r.s r.t)) * (X - C r.tj) * (X - C r.tk) := by
  simp [cubic, Cubic.toPoly, h.sum, h.sym, h.prod]
  ring

theorem polynomialDescent (h : r.Good) :
    (r.tj - r.tk) ^ 2 * r.s (((r.cubic.toPoly.map r.i).derivative).eval r.t) ^ 2 =
      r.b r.cubic.discr ∧
    r.i r.T * r.U = r.i (r.N * r.cubic.discr) / r.p *
      (r.w / ((r.cubic.toPoly.map r.i).derivative).eval r.t) ^ 2 := by
  rw [r.cubicDiscr, r.cubicDerivative]
  exact ⟨(r.descend h).discriminant, (r.descend h).inside⟩

end Row

/- Only the original ideal factorization, the factorizations of rational primes,
and the original norm enter the ideal realization. -/
section Ideals
variable {R : Type} [CommRing R]

def scalarIdeal (R : Type) [CommRing R] : ℕ →* Ideal R where
  toFun n := Ideal.span {(n : R)}
  map_one' := by simp
  map_mul' x y := by simp [Ideal.span_singleton_mul_span_singleton]

theorem supportedProduct {S : Finset ℕ} {D : Data} {m : ℕ}
    (hm : Solution S D m) : m = ∏ p ∈ S, p ^ m.factorization p := by
  have sub : m.primeFactors ⊆ S := by
    intro ℓ h
    by_contra hn
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at h
    exact h (hm.2.2.1 ℓ hn)
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm.1.ne'
    _ = ∏ p ∈ S, p ^ m.factorization p := by
      apply Finset.prod_subset sub
      intro p _ hn
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hn
      rw [hn, pow_zero]

theorem idealSquare {S : Finset ℕ} {D : Data} [∀ p, Fintype (D.J p)]
    (P : (p : ℕ) → D.J p → Ideal R) (A : Ideal R) (hi : IntegralOn S D)
    (ha : A = ∏ p ∈ S, ∏ j, P p j ^ (D.a p j + D.δ p j).toNat)
    (hr : ∀ p ∈ S, Ideal.span {(p : R)} = ∏ j, P p j ^ D.e p j)
    {m : ℕ} (hm : Solution S D m) :
    ∃ I : Ideal R, Ideal.span {(m : R)} * A = I ^ 2 := by
  let K := fun (p : ℕ) (j : D.J p) =>
    D.e p j * m.factorization p + (D.a p j + D.δ p j).toNat
  refine ⟨∏ p ∈ S, ∏ j, P p j ^ (K p j / 2), ?_⟩
  change scalarIdeal R m * A = _
  conv_lhs => lhs; rw [supportedProduct hm, map_prod]
  rw [ha, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p h
  rw [map_pow]
  change Ideal.span {(p : R)} ^ m.factorization p * _ = _
  rw [hr p h, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [← pow_mul, ← pow_add, ← pow_mul]
  change P p j ^ K p j = _
  obtain ⟨k, hk⟩ := (hm.2.2.2.1 p h).2 j
  have hK : (K p j : ℤ) = 2 * (k : ℤ) := by
    unfold K
    rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg ((hi p h).2 j), add_comm]
    exact hk
  congr 1
  omega

theorem quarticRoot [IsDedekindDomain R] [Infinite R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (rank : Module.finrank ℤ R = 4) (S : Finset ℕ) (D : Data) [∀ p, Fintype (D.J p)]
    (hi : IntegralOn S D)
    (hp : ∀ p ∈ S, Presented p (D.a p) (D.δ p) (D.e p))
    (P : (p : ℕ) → D.J p → Ideal R) (A : Ideal R) (Δ : ℤ)
    (ha : A = ∏ p ∈ S, ∏ j, P p j ^ (D.a p j + D.δ p j).toNat)
    (hr : ∀ p ∈ S, Ideal.span {(p : R)} = ∏ j, P p j ^ D.e p j)
    (hn : Ideal.absNorm A = Δ.natAbs ^ 2) :
    ∃! m, Solution S D m ∧ ∃ I : Ideal R, Ideal.span {(m : R)} * A = I ^ 2 ∧
      Ideal.absNorm I = m ^ 2 * Δ.natAbs := by
  obtain ⟨m, hm, unique⟩ := application S D hi hp
  obtain ⟨I, he⟩ := idealSquare P A hi ha hr hm
  refine ⟨m, ⟨hm, I, he, ?_⟩, fun m' h => unique m' h.1⟩
  have hnI : Ideal.absNorm I ^ 2 = (m ^ 2 * Δ.natAbs) ^ 2 := by
    rw [← map_pow, ← he, map_mul, hn, Ideal.absNorm_span_natCast, rank]
    ring
  exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) hnI

end Ideals
end
end R09Parity76
