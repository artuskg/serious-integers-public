import R09Chart83Freeze

open scoped NumberField nonZeroDivisors
open NumberField R09Trace80 FractionalIdeal IsDedekindDomain
namespace R09Chart83

section Ideals
variable {F : Type} [Field F] [NumberField F]

/-- If every product vanished in the residue field, the product ideal
would send 1 into the prime. Normalize one product by lifting its inverse. -/
theorem localPair (I : FI F) (hi : I ≠ 0) (p : HeightOneSpectrum (𝓞 F)) :
    ∃ a ∈ I⁻¹, ∃ b ∈ I, ∃ z : 𝓞 F, algebraMap (𝓞 F) F z = a*b ∧
      Ideal.Quotient.mk p.asIdeal z = 1 := by
  have somePair : ∃ a ∈ I⁻¹, ∃ b ∈ I, ∃ z : 𝓞 F,
      algebraMap (𝓞 F) F z = a*b ∧ z ∉ p.asIdeal := by
    by_contra! hn
    have hle : I⁻¹*I ≤ (p.asIdeal : FI F) := by
      change ((I⁻¹ * I : FI F) : Submodule (𝓞 F) F) ≤ _
      rw [FractionalIdeal.coe_mul]
      apply Submodule.mul_le.mpr
      intro a ha b hb
      obtain ⟨z,hz⟩ := (mem_one_iff _).mp ((mem_inv_iff hi).mp ha _ hb)
      exact (mem_coeIdeal _).mpr ⟨z,hn a ha b hb z hz,hz⟩
    rw [inv_mul_cancel₀ hi] at hle
    obtain ⟨x,hx,hx'⟩ := (mem_coeIdeal _).mp (hle (one_mem_one _))
    have he := (IsFractionRing.injective (𝓞 F) F) (hx'.trans (map_one _).symm)
    rw [he] at hx
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hx)
  obtain ⟨a,ha,b,hb,z,hz,hp⟩ := somePair
  have hv : IsUnit (Ideal.Quotient.mk p.asIdeal z) := by
    let := Ideal.Quotient.field p.asIdeal
    exact isUnit_iff_ne_zero.mpr (Ideal.Quotient.eq_zero_iff_mem.not.mpr hp)
  obtain ⟨r,hr⟩ := hv.exists_right_inv
  obtain ⟨s,hs⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨a,ha,_,scale_mem hb s,z*s,by rw [map_mul,hz,mul_assoc],by rw [map_mul,hs,hr]⟩

/-- All height-one primes containing 2, without repetitions. -/
abbrev AboveTwo (F : Type) [Field F] [NumberField F] :=
  {p : HeightOneSpectrum (𝓞 F) // p.asIdeal ∣ Ideal.span {(2 : 𝓞 F)}}

theorem twoIdeal_ne : Ideal.span {(2 : 𝓞 F)} ≠ 0 :=
  fun h => two_ne_zero (Ideal.span_singleton_eq_bot.mp h)

/-- Coprimality in the order supplies an inverse modulo the entire principal ideal.
The second Bézout coefficient gives the signed error term. -/
theorem fullInverse (z : 𝓞 F)
    (h : ∀ p : AboveTwo F, Ideal.Quotient.mk p.val.asIdeal z = 1) :
    ∃ r u : 𝓞 F, z*r = 1+2*u := by
  have hc : IsCoprime z (2 : 𝓞 F) := by
    apply (Ideal.isCoprime_span_singleton_iff _ _).mp
    apply Ideal.coprime_of_no_prime_ge
    intro P hz ht hp
    have hne : P ≠ ⊥ := by
      intro he
      exact twoIdeal_ne (le_bot_iff.mp (he ▸ ht))
    let p : AboveTwo F := ⟨⟨P,hp,hne⟩,Ideal.dvd_iff_le.mpr ht⟩
    have hz0 : Ideal.Quotient.mk P z = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem P).mp hz)
    have ho : Ideal.Quotient.mk P 1 = 0 := (map_one _).trans ((h p).symm.trans hz0)
    exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp ho))
  obtain ⟨r,s,he⟩ := hc
  exact ⟨r,-s,by linear_combination he⟩

/-- Patch the two coordinates separately. Integral cross-products permit
reduction of the full double sum even when neither coordinate is integral. -/
theorem dyadicPair : DyadicPair := by
  classical
  intro F _ _ I hi
  let : Fintype (AboveTwo F) := (Ideal.finite_factors (twoIdeal_ne (F := F))).fintype
  let P := fun i : AboveTwo F => i.val.asIdeal
  have cop : Pairwise (Function.onFun IsCoprime P) := by
    intro i j hij
    exact Ideal.isCoprime_of_isMaximal (fun e => hij (Subtype.ext (HeightOneSpectrum.ext e)))
  choose a ha b hb z hz hone using fun i : AboveTwo F => localPair I hi i.val
  choose t ht using fun i : AboveTwo F =>
    Ideal.pi_quotient_surjective cop (Pi.single i 1)
  let f := algebraMap (𝓞 F) F
  have cross (i j : AboveTwo F) : ∃ x : 𝓞 F, f x = a i * b j :=
    (mem_one_iff _).mp ((mem_inv_iff hi).mp (ha i) _ (hb j))
  choose m hm using cross
  let A := ∑ i, a i * f (t i)
  let B := ∑ j, b j * f (t j)
  let Z := ∑ i, ∑ j, m i j * t i * t j
  have H : f Z = A*B := by
    unfold Z A B
    rw [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,map_mul,hm]
    ring
  have unit (l : AboveTwo F) : Ideal.Quotient.mk (P l) Z = 1 := by
    unfold Z
    simp only [map_sum,map_mul,ht]
    rw [Fintype.sum_eq_single l,Fintype.sum_eq_single l]
    · have hml : m l l = z l :=
        (IsFractionRing.injective (𝓞 F) F) ((hm l l).trans (hz l).symm)
      rw [hml,Pi.single_eq_same,mul_one,mul_one]
      exact hone l
    · intro j hj
      rw [Pi.single_eq_of_ne hj.symm,mul_zero]
    · intro i hi'
      apply Finset.sum_eq_zero
      intro j _
      rw [Pi.single_eq_of_ne hi'.symm,mul_zero,zero_mul]
  obtain ⟨r,u,hu⟩ := fullInverse Z unit
  have hA : A ∈ I⁻¹ :=
    (I⁻¹ : FI F).coeToSubmodule.sum_mem (fun i _ => scale_mem (ha i) (t i))
  have hB : B ∈ I := I.coeToSubmodule.sum_mem (fun j _ => scale_mem (hb j) (t j))
  refine ⟨A,hA,_,scale_mem hB r,u,?_⟩
  change A * (B * f r) = 1+2*f u
  rw [← mul_assoc,← H,← map_mul,hu,map_add,map_one,map_mul,map_ofNat]

end Ideals

section Determinant
variable {n : ℕ}

/-- A product with two selected perturbation entries vanishes in ℤ/8. -/
theorem killTwo (x y : Oct) : 4*x * (4*y) = 0 := by
  rw [show (4:Oct)*x*(4*y) = (4*4)*(x*y) by ring,show (4:Oct)*4 = 0 by decide,zero_mul]

theorem diagonalProduct (s : Finset (Fin n)) (g : Fin n → Oct) :
    ∏ i ∈ s, (1 + 4*g i) = 1 + 4 * ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,add_mul,one_mul,mul_add,mul_one,
        killTwo,add_zero]
    ring

/-- A moved index and its image are distinct moved indices. -/
theorem offDiagonal (M : Matrix (Fin n) (Fin n) Oct)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    ∏ i, (1 + 4 • M : Matrix (Fin n) (Fin n) Oct) (σ i) i = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
    by_contra! h
    exact hσ (Equiv.ext h)
  have hj : σ (σ i) ≠ σ i := σ.injective.ne hi
  let g := fun j => (1 + 4 • M : Matrix (Fin n) (Fin n) Oct) (σ j) j
  change ∏ j, g j = 0
  have hmem : σ i ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ g (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ g hmem,← mul_assoc]
  have entry (j) (hj' : σ j ≠ j) : g j = 4*M (σ j) j := by
    unfold g
    rw [Matrix.add_apply,Matrix.one_apply_ne hj',zero_add,Matrix.smul_apply,
      nsmul_eq_mul,Nat.cast_ofNat]
  rw [entry i hi,entry (σ i) hj,killTwo,zero_mul]

theorem octDet (M : Matrix (Fin n) (Fin n) Oct) :
    (1 + 4 • M).det = 1 + 4 * M.trace := by
  rw [Matrix.det_apply', Fintype.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one,Units.val_one,Int.cast_one,one_mul,
      Equiv.Perm.one_apply,Matrix.add_apply,Matrix.one_apply_eq,Matrix.smul_apply]
    simp only [nsmul_eq_mul,Nat.cast_ofNat]
    exact diagonalProduct Finset.univ M.diag
  · intro σ hσ
    rw [offDiagonal M σ hσ,mul_zero]

theorem detLaw : DetLaw := by
  intro n M
  let f := Int.castRingHom Oct
  change f (1 + 4 • M).det = 1 + 4 * f M.trace
  rw [RingHom.map_det,map_add,map_one,map_nsmul,octDet]
  simp [Matrix.trace,Matrix.diag_apply,map_sum]

/-- A rational square root of an integer is integral over ℤ. -/
theorem squareDescent (d : ℤ) (hd : IsSquare (d : ℚ)) : IsSquare d := by
  obtain ⟨q,hq⟩ := hd
  have hi : IsIntegral ℤ (q^2) := by
    rw [sq,← hq]
    exact isIntegral_algebraMap
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 2) hi
  refine ⟨z,Int.cast_injective (α := ℚ) ?_⟩
  rw [Int.cast_mul,hq,← hz]
  simp

theorem oddSquare (q : Oct) (h : parity q = 1) : q*q = 1 :=
  (by decide : ∀ y : Oct, parity y = 1 → y*y = 1) q h

theorem traceBitOfSquare (M : Matrix (Fin n) (Fin n) ℤ)
    (hd : IsSquare ((1 + 4 • M).det : ℚ)) : (M.trace : Bit) = 0 := by
  obtain ⟨z,hz⟩ := squareDescent _ hd
  have h := detLaw n M
  rw [hz,Int.cast_mul] at h
  have ho : parity (z : Oct) = 1 :=
    (by decide : ∀ x t : Oct, x*x = 1+4*t → parity x = 1) _ _ h
  rw [oddSquare _ ho] at h
  have he : parity (M.trace : Oct) = 0 :=
    (by decide : ∀ t : Oct, 1 = 1+4*t → parity t = 0) _ h
  rwa [map_intCast] at he

end Determinant

section Order
variable {F : Type} [Field F] [NumberField F]

theorem normInBasis (k : 𝓞 F) :
    Algebra.norm ℚ (algebraMap (𝓞 F) F (1+4*k)) =
      ((1 + 4 • Algebra.leftMulMatrix (Module.finBasis ℤ (𝓞 F)) k).det : ℚ) := by
  rw [Algebra.norm_localization ℤ ℤ⁰,Algebra.norm_eq_matrix_det (Module.finBasis ℤ (𝓞 F))]
  have he : 1 + 4*k = 1 + (4 : ℕ) • k := by rw [nsmul_eq_mul,Nat.cast_ofNat]
  rw [he,map_add,map_one,map_nsmul]
  simp

theorem normParity : NormParity := by
  intro F _ _ k h
  rw [normInBasis] at h
  rw [Algebra.trace_eq_matrix_trace (Module.finBasis ℤ (𝓞 F))]
  exact traceBitOfSquare _ h

end Order

theorem result : Target := ⟨dyadicPair,normParity⟩

end R09Chart83
