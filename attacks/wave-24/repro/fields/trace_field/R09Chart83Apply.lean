import R09Chart83

open scoped NumberField
open NumberField R09Trace80
namespace R09Chart83

/-- Keep the same witnesses, without requiring an integral model for the
standalone base chart. -/
theorem baseChart {F : Type} [Field F] [NumberField F] (I : FI F) (hi : I ≠ 0) :
    ∃ a ∈ I⁻¹, ∃ b ∈ I, ∃ u : 𝓞 F, a*b = 1+2*algebraMap (𝓞 F) F u ∧ Chart I⁻¹ a := by
  obtain ⟨a,ha,b,hb,u,hu⟩ := dyadicPair F I hi
  exact ⟨a,ha,b,hb,u,hu,chartOfPair ha (by rwa [inv_inv]) (inv_ne_zero hi) u hu⟩

theorem bothCharts {F : Type} [Field F] [NumberField F] {σ c : F} {k : 𝓞 F}
    {I B : FI F} (hi : I ≠ 0) (hs : σ ≠ 0) (hB : principal σ = B^2)
    (hk : σ*c^2 = algebraMap (𝓞 F) F (1+4*k)) :
    ∃ a ∈ I⁻¹, ∃ b ∈ I, ∃ u : 𝓞 F, a*b = 1+2*algebraMap (𝓞 F) F u ∧
      Chart I⁻¹ a ∧ Chart (I*B)⁻¹ (a*c) := by
  obtain ⟨a,ha,b,hb,u,hu,hc⟩ := baseChart I hi
  exact ⟨a,ha,b,hb,u,hu,hc,twistChart hi hs hB hk ha hb u hu⟩

theorem modelParity {F : Type} [Field F] [NumberField F] {σ c : F} {k : 𝓞 F}
    (hs : FiniteUnramified σ) (hk : σ*c^2 = algebraMap (𝓞 F) F (1+4*k)) :
    ((Algebra.trace ℤ (𝓞 F) k : ℤ) : Bit) = 0 :=
  useNorm normParity hs hk

theorem fieldUse : FieldUse := consume dyadicPair normParity
theorem modelUse : ModelUse := supply fieldUse

/-- The other factors of the signed composition remain explicit. -/
theorem conditionalField : Composition → PairingTrace → VanDerBlij → FieldGoal :=
  remaining dyadicPair normParity

end R09Chart83
