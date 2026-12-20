import R09Pairing83

open scoped NumberField nonZeroDivisors BigOperators
open NumberField FractionalIdeal R09Trace80 R09Trace80.Decomposition

namespace R09Pairing83

section Charts
variable {F : Type} [Field F] [NumberField F]

theorem normTransport {σ c : F} {k : 𝓞 F} (hn : IsSquare (Algebra.norm ℚ σ))
    (hk : σ*c^2 = algebraMap (𝓞 F) F (1+4*k)) :
    IsSquare (Algebra.norm ℚ (algebraMap (𝓞 F) F (1+4*k))) := by
  obtain ⟨r,hr⟩ := hn
  refine ⟨r * Algebra.norm ℚ c,?_⟩
  rw [← hk,map_mul,map_pow,hr]
  ring

omit [NumberField F] in
theorem octChange (t : 𝓞 F →+ ℤ) (k x : 𝓞 F) :
    (t ((1+4*k)*x) : Oct) = (t x : Oct) + 4 * (t (k*x) : Oct) := by
  have h (y : 𝓞 F) : octTrace t (4*y) = 4 * octTrace t y := by
    simpa only [nsmul_eq_mul,Nat.cast_ofNat] using map_nsmul (octTrace t) 4 y
  change octTrace t ((1+4*k)*x) = octTrace t x + 4 * octTrace t (k*x)
  rw [add_mul,one_mul,mul_assoc,map_add,h]

/-- The same ideal pair and integral trace determine both charts. This step
needs exactly the single correction for this k. -/
theorem chartDifference (v : VanDerBlij) {β σ c a b : F} {I B : FI F} {k : 𝓞 F}
    (hs : σ ≠ 0) (hb : β ≠ 0) (hi : principal β * delta F = I^2)
    (hB : principal σ = B^2) (hk : σ*c^2 = algebraMap (𝓞 F) F (1+4*k))
    (hI : I ≠ 0) (ha : a ∈ I⁻¹) (hb' : b ∈ I)
    (u : 𝓞 F) (hu : a*b = 1+2*algebraMap (𝓞 F) F u) :
    ∃ t : 𝓞 F →+ ℤ, IntegralTrace β a t ∧ Perfect t ∧
      ∀ w : 𝓞 F, (∀ x, parity (t (x^2) : Oct) = parity (t (x*w) : Oct)) →
      ((sig (negatives (β*σ)) - sig (negatives β) : ℤ) : Oct) =
        4 * (t (k*w^2) : Oct) := by
  obtain ⟨hl,hl'⟩ := latticeLaw F σ β I B hs hb hi hB
  have hc := chartOfPair ha (by rw [inv_inv]; exact hb' : b ∈ (I⁻¹)⁻¹) (inv_ne_zero hI) u hu
  have hc' := twistChart hI hs hB hk ha hb' u hu
  obtain ⟨t,ht⟩ := orderTrace hl ha
  have hp : Perfect t := perfectOrder hl hc ht hb' hI u hu
  refine ⟨t,ht,hp,?_⟩
  intro w hw
  have base := fromChart v hb hl hc ht w hw
  have twist := fromChart v (mul_ne_zero hb hs) hl' hc' (parallelTrace ht hk) w (by
    intro x
    change traceBit t ((1+4*k)*x^2) = traceBit t ((1+4*k)*(x*w))
    rw [twistedParity,twistedParity]
    exact hw x)
  change (sig (negatives (β*σ)) : Oct) = (t ((1+4*k)*w^2) : Oct) at twist
  rw [Int.cast_sub,base,twist,octChange,add_sub_cancel_left]

theorem divs {β σ : F} (hb : β ≠ 0) (hs : σ ≠ 0)
    (h : ((sig (negatives (β*σ)) - sig (negatives β) : ℤ) : Oct) = 0) :
    8 ∣ sig (negatives (β*σ)) - sig (negatives β) ∧
      4 ∣ negativeSum (negatives β) (negatives σ) := by
  have hd : 8 ∣ sig (negatives (β*σ)) - sig (negatives β) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h
  refine ⟨hd,(signEquivalence _ _).mp ?_⟩
  rwa [← signs_mul hb hs]

end Charts

/-- Shared assembly with the pointwise rival, on identical data. -/
theorem fromSingle (d : DyadicPair) (s : SingleCorrection) (v : VanDerBlij) : FieldGoal := by
  intro F _ _ σ hs
  have hn := normSquare σ hs
  refine ⟨hn,?_⟩
  intro β I hb hi
  by_cases h : IsSquare σ
  · obtain ⟨h1,h2⟩ := squareSignature hs.1 h hb
    rw [h1,h2,sub_self]
    exact ⟨dvd_zero _,dvd_zero _⟩
  obtain ⟨B,hB⟩ := idealSquare σ hs
  obtain ⟨c,k,hk⟩ := integralModel σ hs
  have hsq := normTransport hn hk
  have hI : I ≠ 0 := by
    intro hz
    have hne : principal β * delta F ≠ 0 :=
      mul_ne_zero (spanSingleton_ne_zero_iff.mpr hb) (coeIdeal_ne_zero.mpr differentIdeal_ne_bot)
    exact hne (by rw [hi,hz]; simp)
  obtain ⟨a,ha,b,hb',u,hu⟩ := d F I hI
  obtain ⟨t,_,hp,hd⟩ := chartDifference v hs.1 hb hi hB hk hI ha hb' u hu
  obtain ⟨w,hw,hzero⟩ := s F t hp k hsq
  exact divs hb hs.1 ((hd w hw).trans ((mask4 _).mpr hzero))

theorem composition : DyadicPair → NormParity → PairingTrace → VanDerBlij → FieldGoal :=
  fun d n p => fromSingle d (compareSingle p n)

theorem delivery : DyadicPair → NormParity → VanDerBlij → FieldGoal :=
  consume pairingTrace composition

theorem fieldQuartic (d : DyadicPair) (n : NormParity) (v : VanDerBlij)
    (F : Type) [Field F] [NumberField F] (σ β : F) (I : FI F)
    (hs : FiniteUnramified σ) (hb : β ≠ 0) (hi : principal β * delta F = I^2)
    (hz : sig (negatives β) = 0) (h4 : |sig (negatives (β*σ))| ≤ 4) :
    sig (negatives (β*σ)) = 0 :=
  consumeBalanced pairingTrace composition d n v F σ β I hs hb hi hz h4

end R09Pairing83
#check R09Pairing83.normTransport
#print R09Pairing83.normTransport
#print axioms R09Pairing83.normTransport
#check R09Pairing83.octChange
#print R09Pairing83.octChange
#print axioms R09Pairing83.octChange
#check R09Pairing83.chartDifference
#print R09Pairing83.chartDifference
#print axioms R09Pairing83.chartDifference
#check R09Pairing83.divs
#print R09Pairing83.divs
#print axioms R09Pairing83.divs
#check R09Pairing83.fromSingle
#print R09Pairing83.fromSingle
#print axioms R09Pairing83.fromSingle
#check R09Pairing83.composition
#print R09Pairing83.composition
#print axioms R09Pairing83.composition
#check R09Pairing83.delivery
#print R09Pairing83.delivery
#print axioms R09Pairing83.delivery
#check R09Pairing83.fieldQuartic
#print R09Pairing83.fieldQuartic
#print axioms R09Pairing83.fieldQuartic
