import R09Fibres89

noncomputable section
open Module Eval86
universe u v
namespace Fibres89
namespace Applied
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {G : Type u} [AddCommGroup G] [Finite G]

theorem mark (j : J G) (w : W G) : Canonical j w :=
  (solution.{u,0} G j).classes w

theorem incompleteAllowed (j : J G) (C : Labels.{u,v} G)
    [∀ w, Finite (C w)] (F : Rel C) (a : Valid j F) : Price j F :=
  useOrdinary solution j C F a

theorem completeMap (j : J G) (C : Labels.{u,v} G)
    [∀ w, Finite (C w)] (q : ∀ w, Up j w → C w) (a : ExactMap j q) :
    Valid j (graphOf j q) ∧ Complete j (graphOf j q) ∧
      Price j (graphOf j q) ∧ 4 * N C = ceiling4 j :=
  useExact solution j C q a

theorem byRepresentatives (j : J G) (C : Labels.{u,v} G)
    [∀ w, Finite (C w)] (F : Rel C) (a : Valid j F) :
    (∀ w, Identify j F w) ∧
    4 * (N C + M j F) = sizeX G * ((sizeX G - 1) +
      (2 ^ (dimX G - Radical86.s (R j)) - 1)) ∧
    4 * N C ≤ ceiling4 j ∧ (4 * N C = ceiling4 j ↔ Complete j F) ∧
    2 * N C ≤ sizeX G * (sizeX G - 1) ∧
    (2 * N C = sizeX G * (sizeX G - 1) ↔ Complete j F ∧ Radical86.Symmetric (R j)) := by
  have p := incompleteAllowed j C F a
  exact ⟨p.identify,p.identity,p.sharp,p.sharpIff,p.uniform,p.uniformIff⟩

theorem byDeficit (j : J G) (C : Labels.{u,v} G)
    [∀ w, Finite (C w)] (F : Rel C) (a : Valid j F) :
    rk (R j) + finrank k (T G ⧸ Covered j) + r₄ G = dimX G ∧
    Radical86.s (R j) + 2 * (deficit j + r₄ G) ≤ 2 * dimX G ∧
    2 * (deficit j + r₄ G) - dimX G ≤ dimX G - Radical86.s (R j) ∧
    (0 < low j → (∃ w : W G, w.val ∈ Radical86.rad (R j) ∧ Rad j w.val) ∧
      (Complete j F → sizeX G * ((sizeX G - 1) + (2 ^ low j - 1)) ≤ 4 * N C)) := by
  have b := (solution.{u,v} G j).bounds
  exact ⟨b.rank,b.symRank,b.forced,fun h =>
    ⟨b.positive h,(incompleteAllowed j C F a).lower h⟩⟩

theorem bothPackages (j : J G) (C : Labels.{u,v} G)
    [∀ w, Finite (C w)] (F : Rel C) (a : Valid j F) :
    Nat.card (T G) = Nat.card (X G) ∧ rk (ev G) - rk (R j) = deficit j ∧
    4 * (N C + M j F) = Radical86.h (X G) *
      ((Radical86.h (X G) - 1) + Radical86.L (R j)) := by
  have e := (Eval86.applied G).counts
  exact ⟨e.1.trans e.2,(Eval86.useDeficit j).2.1,by
    rw [(incompleteAllowed j C F a).split]
    exact (Radical86.Applied.identityFamily (R j)).1⟩

theorem shift (j j' : J G) (a : ∀ x, (j x).val - (j' x).val ∈ D G) :
    Invariant j j' ∧ R j = R j' :=
  ⟨(solution.{u,0} G j).change j' a,(Eval86.twoMaps j j').mpr a⟩

open Test

theorem afterDeletion : Price downJ reduced ∧ N kept = 2 ∧ M downJ reduced = 1 ∧
    4 * N kept < ceiling4 downJ ∧ 2 * N kept < coarse P := by
  have p := incompleteAllowed downJ kept reduced validReduced
  exact ⟨p,deleted.1,deleted.2,lt_of_le_of_ne p.sharp (mt p.sharpIff.mp incomplete),
    lt_of_le_of_ne p.uniform (fun e => incomplete (p.uniformIff.mp e).1)⟩

theorem completePlane : Complete downJ (graphOf downJ (C := one) label) ∧
    N one = 3 ∧ M downJ (graphOf downJ (C := one) label) = 0 ∧
    4 * N one = ceiling4 downJ ∧ 2 * N one < coarse P := by
  obtain ⟨_,c,p,e⟩ := completeMap downJ one label exactOne
  exact ⟨c,threeLabels,p.nothingMissing.mpr c,e,
    lt_of_le_of_ne p.uniform (fun h => rankTrap.2.2.1 (p.uniformIff.mp h).2)⟩

theorem symmetricPlane : Complete jI (graphOf jI (C := idLabels) idMap) ∧
    N idLabels = 6 ∧ 2 * N idLabels = coarse P := by
  have : ∀ w, Finite (idLabels w) := fun _ => Module.finite_of_finite k
  obtain ⟨_,c,p,_⟩ := completeMap jI idLabels idMap exactIdentity
  exact ⟨c,identitySix.2,p.uniformIff.mpr ⟨c,identitySix.1⟩⟩

theorem visibleShift : line v ≠ line v + line h ∧ Invariant (line v) (line v + line h) :=
  ⟨distinctVisible.1,(shift _ _ distinctVisible.2.1).1⟩

theorem emptyCase (C : Labels.{0,v} U) [∀ w, Finite (C w)] (F : Rel C) :
    Price (0 : J U) F ∧ Complete (0 : J U) F ∧ N C = 0 ∧ M (0 : J U) F = 0 ∧
      2 * N C = coarse U := by
  have em := emptyMarks.2.2.1
  have a : Valid (0 : J U) F :=
    ⟨fun w => (em.false w).elim,fun w => (em.false w).elim,fun w => (em.false w).elim⟩
  have p := incompleteAllowed _ C F a
  have c : Complete (0 : J U) F := fun w => (em.false w).elim
  have t : N C = 0 := by simp [N,Radical86.total,emptyMarks.2.2.2.1]
  exact ⟨p,c,t,p.nothingMissing.mpr c,by rw [t,emptyMarks.2.2.2.2.2.2]⟩

theorem positiveExample :
    low (0 : J P) = 2 ∧ (∃ w : W P, Rad (0 : J P) w.val) ∧
    24 ≤ 4 * N (fun w => D₀ (0 : J P) w) := by
  have hd : dimX P = 2 :=
    Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) ((Radical86.bits (X P)).symm.trans fourChars)
  have hz : R (0 : J P) = 0 :=
    ((Eval86.applied P).zero 0).mpr (fun _ => (D P).zero_mem)
  have hr : rk (R (0 : J P)) = 0 := by rw [hz,rk,LinearMap.range_zero,finrank_bot]
  have l : low (0 : J P) = 2 := by
    have t := (bounds (0 : J P)).rank
    unfold low
    omega
  have hp : 0 < low (0 : J P) := by omega
  obtain ⟨w,_,hw⟩ := (bounds (0 : J P)).positive hp
  have : ∀ w, Finite (D₀ (0 : J P) w) := fun _ => Module.finite_of_finite k
  obtain ⟨_,c,p,_⟩ := completeMap 0 (fun w => D₀ (0 : J P) w) (fun w => project 0 w)
    (fun w => ⟨project_onto 0 w,project_eq 0 w⟩)
  have lower := p.lower hp c
  rw [l, show sizeX P = 4 from fourChars] at lower
  exact ⟨l,⟨w,hw⟩,lower⟩

theorem frozenUse :
    4 * N kept < ceiling4 downJ ∧ 4 * N one = ceiling4 downJ ∧
    2 * N idLabels = coarse P ∧ Invariant (line v) (line v + line h) :=
  concrete solution
end Applied
end Fibres89
