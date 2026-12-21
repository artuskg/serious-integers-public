import R09Wild88

namespace Wild88
namespace Applied

theorem fromArithmetic {K E V W : Type} [Field K] [CharZero K] [Field E]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (a : Arithmetic K E) (q : Frame V W) (p : Point V W)
    (laws : Laws q) (reads : Reads a q p) (tests : Tests q p) :
    Wild (wildRow q p) ∧ Identities (wildRow q p) ∧ Addition (wildRow q p) := by
  have ready := (solution.adapter K E V W a q p laws reads tests).2.2.2.2.1
  have w := Wild.intro q p laws ready
  exact ⟨w,solution.wild _ w⟩

theorem applyMixed : MixedClaim := mixedFrom solution.localBits solution.sums

open Model

theorem atOne : Cross q positive ∧ Outcome q positive := consumeLocal solution.localBits

theorem withColumns (columns : Columns (U ∪ T) rows) : Sums (U ∪ T) rows :=
  applyMixed Bool U T rows split.1 useWild useOther columns

theorem combined : Sums (U ∪ T) rows := consumeMixed applyMixed

theorem totals :
    (∑ i ∈ U ∪ T, (rows i).A) = 0 ∧ (∑ i ∈ U ∪ T, (rows i).B) = 1 ∧
    (∑ i ∈ U ∪ T, (rows i).C) = 0 ∧ (∑ i ∈ U ∪ T, (rows i).minus) = 1 := by
  obtain ⟨ha,hb,hc,hm⟩ := withColumns cancel
  rw [checkTotal.2.1] at hb hm
  rw [checkTotal.2.2] at hc hm
  exact ⟨ha,hb,hc,hm.trans (add_zero 1)⟩

theorem frozenUse : (Cross q positive ∧ Outcome q positive) ∧
    Sums (U ∪ T) rows ∧ (∑ i ∈ U ∪ T, (rows i).minus) = 1 := consume solution

end Applied
end Wild88
