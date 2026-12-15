import DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine

/-- Check a condition on every frame, including every permutation. -/
def checkAll (r : Datum → ℕ → Pattern → Formula) (d : Datum) (n : ℕ) : Bool :=
  let k := d.1.1.length
  !(evalBool (someOf (shapes k k) fun p =>
    if (dom p).isEmpty then fail else
      Encode.bind (width k p) (both (presentation d p) (.neg (r d n p)))))

theorem checkAll_comp {r : Datum → ℕ → Pattern → Formula} (hr : Prog r) :
    Computable₂ (checkAll r) := by
  apply toComp₂
  unfold checkAll
  simp only [← Bool.cond_decide,d_eq]
  code_proof

theorem checkAll_iff (r : Datum → ℕ → Pattern → Formula) (d : Datum) (n : ℕ) :
    checkAll r d n = true ↔
    ∀ (p : Pattern), Shape d.1.1.length p →
      ∀ v : ℕ → ℝ, (∀ i, v (width d.1.1.length p + i) = 0) →
        evalFormula v (presentation d p) → evalFormula v (r d n p) := by
  simp only [checkAll,Bool.not_eq_true',← Bool.not_eq_true,
    ← decide_formula Sym.kernels_proved,truth,some_spec,not_exists]
  refine forall_congr' fun p => ?_
  rw [shapes_spec]
  by_cases hd : dom p = []
  · simp [hd,Shape,fail,evalFormula,Term.val]
  · simp only [List.isEmpty_eq_false_iff.mpr hd,Bool.false_eq_true,↓reduceIte,bind_spec,
      both_spec,evalFormula,Shape]
    have h := slots_ge p
    constructor
    · intro hn hp v hv ha
      by_contra he
      exact hn ⟨⟨h.trans hp.1,hp.1⟩,v,hv,ha,he⟩
    · rintro h' ⟨hp,v,hv,ha,he⟩
      exact he (h' ⟨hp.2,hd⟩ v hv ha)

/-- Total minimization on canonical data. -/
theorem least_comp {f : Datum → ℕ → Bool} (hc : Computable₂ f)
    (h : ∀ d, ∃ n, f d n = true) : Computable (fun d => Nat.find (h d)) := by
  apply (Partrec.rfind hc.partrec₂).of_eq_tot
  intro d
  exact Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec (h d)).symm,
    fun hm => Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (h d) hm)).symm⟩

end Row31.Ladder
