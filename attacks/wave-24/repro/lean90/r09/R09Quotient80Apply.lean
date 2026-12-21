import R09Quotient80

noncomputable section
namespace R09Quotient80

theorem application : Delivery := consume construction

/-- Actual Hom groups on both sides under the named arithmetic identification. -/
def dualIso (s : Sig) (C : Classes s.c) (w : (cubicDual s C).Marks)
    (D : Data (cubicDual s C) w) (J : Classes s.k) (hk : D.K = quarticDual s J) :
    ((C.narrow →* S) ⧸ Subgroup.zpowers (omegaChar w)) ≃* (J.narrow →* S) := by
  change ((cubicDual s C).A ⧸ Subgroup.zpowers (omegaChar w)) ≃* (quarticDual s J).V
  rw [← hk]
  exact D.iso

theorem characterCounts (s : Sig) (C : Classes s.c) (w : (cubicDual s C).Marks)
    (D : Data (cubicDual s C) w) (J : Classes s.k) (hk : D.K = quarticDual s J) :
    2 * Nat.card (J.narrow →* S) = Nat.card (C.narrow →* S) ∧
    Nat.card (C.ordinary →* S) ≤ min (4 * Nat.card (J.ordinary →* S))
      (2 * Nat.card (J.narrow →* S)) ∧
    (Nat.card (C.ordinary →* S) = 2 * Nat.card (J.ordinary →* S) ∨
     Nat.card (C.ordinary →* S) = 4 * Nat.card (J.ordinary →* S)) := by
  rw [Nat.card_congr (ordinaryDual C).toEquiv,Nat.card_congr (ordinaryDual J).toEquiv]
  have t := (application.1 _ w D).2.1
  have x := t.2.2.2.2.2
  rw [hk] at x
  exact ⟨(application.2.2 s C w D J hk).1,x.2,x.1⟩

open scoped Classical in
/-- Extra term in the sum for marks without an all-negative class. -/
def extra {E : Cubic} [Fintype E.Marks] (D : Family E) :=
  ∑ w, if (D w).K.negative then 0 else E.h

open scoped Classical in
theorem exactMass (E : Cubic) [Fintype E.Marks] (D : Family E) :
    4 * mass D = E.h * (E.h - 1) + extra D := by
  have hc : E.h * (E.h - 1) = ∑ _w : E.Marks, E.h := by simp [markNumber,mul_comm]
  unfold mass extra
  rw [Finset.mul_sum,hc,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have t := (application.1 E w (D w)).2.1.2.2.2.2
  by_cases p : (D w).K.negative
  · rw [ite_eq_left p,add_zero]
    exact (t.1.mpr p).symm
  · rw [ite_eq_right p]
    have h := t.2.1.resolve_right (fun e => p (t.1.mp e))
    omega

/-- A family paid entirely by triviality of the marked ordinary duals. -/
theorem trivialQuartics (E : Cubic) [Fintype E.Marks] (D : Family E)
    (t : ∀ w, (D w).K.h = 1) : mass D ≤ 3 ∧ E.h ≤ 4 := by
  have hm : mass D = E.h - 1 := by simp [mass,t,markNumber]
  have b := (application.2.1 E D).2.2.1
  rw [hm] at b
  have hh : E.h ≤ 4 := by
    by_contra! h
    have hp : 0 < E.h - 1 := by omega
    exact (not_lt_of_ge b) (Nat.mul_lt_mul_of_pos_right h hp)
  omega

end R09Quotient80

open R09Quotient80
#check application
#print application
#print axioms application
#check dualIso
#print dualIso
#print axioms dualIso
#check characterCounts
#print characterCounts
#print axioms characterCounts
#check exactMass
#print exactMass
#print axioms exactMass
#check trivialQuartics
#print trivialQuartics
#print axioms trivialQuartics
