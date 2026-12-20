import R09Blij83

open scoped NumberField Matrix BigOperators nonZeroDivisors
open NumberField FractionalIdeal R09Trace80 R09Trace80.Decomposition
namespace R09Blij83

/-- Composition independent of the existence of an arithmetic decomposition. -/
theorem compose : SignedComposition := by
  intro pair norm trace law F _ _ σ hs
  have hn := normSquare σ hs
  refine ⟨hn,?_⟩
  intro β I hb hi
  have hI : I ≠ 0 := by
    intro h
    have hne : principal β * delta F ≠ 0 :=
      mul_ne_zero (spanSingleton_ne_zero_iff.mpr hb) (coeIdeal_ne_zero.mpr differentIdeal_ne_bot)
    exact hne (by rw [hi,h]; simp)
  obtain ⟨B,hB⟩ := idealSquare σ hs
  obtain ⟨c,k,hk⟩ := integralModel σ hs
  have hm : IsSquare (Algebra.norm ℚ (algebraMap (𝓞 F) F (1+4*k))) := by
    rw [← hk,map_mul,map_pow]
    exact hn.mul (IsSquare.sq _)
  obtain ⟨hl,hl'⟩ := latticeLaw F σ β I B hs.1 hb hi hB
  obtain ⟨a,ha,b,hb',u,hu⟩ := pair F I hI
  have hc := chartOfPair ha (by rw [inv_inv]; exact hb' : b ∈ (I⁻¹)⁻¹) (inv_ne_zero hI) u hu
  have hc' := twistChart hI hs.1 hB hk ha hb' u hu
  obtain ⟨t,ht⟩ := orderTrace hl ha
  have hp : Perfect t := perfectOrder hl hc ht hb' hI u hu
  obtain ⟨w,hw,he⟩ := trace F t hp
  have h0 := fromChart law hb hl hc ht w hw
  have h1 := fromChart law (mul_ne_zero hb hs.1) hl' hc' (parallelTrace ht hk) w (by
    intro x
    change traceBit t ((1+4*k)*x^2) = traceBit t ((1+4*k)*(x*w))
    rw [twistedParity,twistedParity]
    exact hw x)
  have hz := (mask4 _).mpr ((he k).trans (norm F k hm))
  have eq : (sig (negatives (β*σ)) : Oct) = (sig (negatives β) : Oct) := by
    rw [h0,h1]
    change (t ((1+4*k)*w^2) : Oct) = (t (w^2) : Oct)
    rw [show (1+4*k)*w^2 = w^2 + (4 : ℕ) • (k*w^2) by rw [nsmul_eq_mul]; push_cast; ring,
      map_add,map_nsmul,nsmul_eq_mul]
    push_cast
    rw [hz,add_zero]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (sig (negatives (β*σ)) -
      sig (negatives β)) 8).mp (by rw [Int.cast_sub,eq,sub_self])
  refine ⟨hd,?_⟩
  rw [signs_mul hb hs.1] at hd
  exact (signEquivalence _ _).mp hd

theorem factors : ArithmeticFactors → FieldGoal :=
  (consumer vanDerBlij compose).1

theorem quartic : ArithmeticFactors → Guarded :=
  (consumer vanDerBlij compose).2.1

theorem signed : DyadicPair → NormParity → PairingTrace → FieldGoal :=
  (consumer vanDerBlij compose).2.2

theorem signedQuartic (d : DyadicPair) (n : NormParity) (p : PairingTrace) :
    Guarded := by
  intro F _ _ σ β I hs hb hi hz h4
  have hd := ((signed d n p F σ hs).2 β I hb hi).1
  rw [abs_le] at h4
  omega

end R09Blij83
#check R09Blij83.compose
#print R09Blij83.compose
#print axioms R09Blij83.compose
#check R09Blij83.factors
#print R09Blij83.factors
#print axioms R09Blij83.factors
#check R09Blij83.quartic
#print R09Blij83.quartic
#print axioms R09Blij83.quartic
#check R09Blij83.signed
#print R09Blij83.signed
#print axioms R09Blij83.signed
#check R09Blij83.signedQuartic
#print R09Blij83.signedQuartic
#print axioms R09Blij83.signedQuartic
