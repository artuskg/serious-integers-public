import R09Descent84

namespace R09Descent84
open R09Swap80

theorem applied : Consumer := adapter construction

theorem appliedAt {V D G : Type} [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup D] [Module F D] [Group G] [Finite G]
    {M : Marks V D} {ρ : G →* P} (N : Input M ρ) :
    (∀ m n, m ≠ 0 → n ≠ 0 → m ≠ n → PairResult (upgrade N) m n) ∧ Result M :=
  (consume N (fields N)).2

theorem modelApplication :
    ∃ L : Bridge Examples.marks Controls.r, Same Examples.legal L ∧
      PairResult L Controls.A Controls.B ∧ Result Examples.marks := by
  obtain ⟨L,hs,hp,hr⟩ := applied W F P Examples.marks Controls.r Examples.legal
  obtain ⟨_,_,_,ha,hb,hab,_⟩ := Examples.marksData
  exact ⟨L, hs, hp _ _ ha hb hab, hr⟩

end R09Descent84
