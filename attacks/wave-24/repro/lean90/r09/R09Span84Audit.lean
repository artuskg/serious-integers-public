import R09Span84Apply

noncomputable section
namespace R09Span84
open R09 Finset
open scoped Classical

theorem emptyApplied :
    ∃ a, Short 0 a ∧ ∀ L, Single L ∅ a ∧ realCount L ∅ (plane L stdB a) = 0 := by
  obtain ⟨a,h,g⟩ := target.2.2.2.1 ∅ 0 emptyZero.1 emptyZero.2.1
  exact ⟨a,h,fun L => ⟨g L,(g L).2.2.2.2.trans card_empty⟩⟩

theorem halfApplied :
    (∃ b N, All stdL {0} b N 15228 539 410000) ∧
    (∃ b N, All stdL {0} b N 40000 1100 1200000 ∧ Retain stdL {0} b N) := by
  have hf := halfControl.2.2.1
  have hv := positive halfControl.1 halfControl.2.1
  obtain ⟨b,N,g⟩ := low stdL {0} 40000 1100 1200000 (by norm_num) hv hf
  exact ⟨sharp halfCube stdL {0} halfControl.1 halfControl.2.1 (fun h => (hf h).elim),
    b,N,g,fun h => (hf h).elim⟩

theorem pairApplied (L : Chart) : Single L xy w ∧ realCount L xy (plane L stdB w) = 2 := by
  have g := onePlane pairControl.2.2.2.2.2.2.1 L
  have h : x ≠ y := by
    intro he
    have t := congrFun he 0
    norm_num [x,y] at t
  exact ⟨g,g.2.2.2.2.trans (by simp [xy,h])⟩

theorem fullApplied (inc : Incidence) :
    ∃ b N A, All stdL grid b N 40000 1100 1200000 ∧ Transfer stdL grid b A ∧
      weight A ≤ 19683 * grid.card ∧ Result stdL grid b A N ∧ PlaneCosts stdL grid b A N := by
  obtain ⟨b,N,g,t⟩ := target.2.2.2.2.1 inc cube stdL grid cubeBody cubePoints
  obtain ⟨A,ht,hw,_,e⟩ := t fullGrid
  exact ⟨b,N,A,g,ht,hw,e⟩

theorem frozenCheck : Frozen ∧ Consumption := ⟨target,applied⟩

end R09Span84
