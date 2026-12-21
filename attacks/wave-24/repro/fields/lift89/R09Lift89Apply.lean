import R09Lift89

noncomputable section
namespace R09
universe u v

theorem applied : Goal.{u,v} := result
theorem appliedGroup (G : Type u) [AddCommGroup G] [Finite G] : GroupLaw G :=
  applied.{u,0}.1 G
theorem appliedSpace {G : Type u} [AddCommGroup G] [Finite G]
    {S : Type v} [AddCommGroup S] [Module K S] [Finite S]
    (π : S →ₗ[K] T G) (i : X G →ₗ[K] S) : SpaceLaw π i :=
  applied.{u,v}.2 G S π i

theorem appliedConsumer {G : Type u} [AddCommGroup G] [Finite G]
    {S : Type v} [AddCommGroup S] [Module K S] [Finite S]
    (π : S →ₗ[K] T G) (i : X G →ₗ[K] S) (b : X G) :
    (Nonempty (Lift b) → ∀ s, L π b s = 0) ∧
    (Function.Surjective π → (∀ s, L π b s = 0) → Nonempty (Lift b)) ∧
    (Q π i b = 1 → ¬ Nonempty (Lift b)) := consume result π i b

open Control

theorem appliedTwo : ¬ Nonempty (Lift bit) := by
  intro h
  have e := (appliedConsumer piTwo (mark 1) bit).1 h (0,1)
  exact (show (1 : K) ≠ 0 by decide) e

theorem appliedFour : Nonempty (Lift red) :=
  (appliedConsumer piFour (mark 1) red).2.1 surjFour fourPolar.2.2

theorem appliedDiag : ¬ Nonempty (Lift bit) :=
  (appliedConsumer piTwo diag bit).2.2 positiveRadical.2.1

theorem appliedProduct :
    Nat.card (kernels proj) = 2 ∧ Nat.card (kernels second) = 0 := by
  have hp : proj ≠ 0 := fun h => (show (1 : K) ≠ 0 by decide)
    (DFunLike.congr_fun h (1,0))
  have hc := (appliedGroup Product).pairCount proj hp ⟨⟨first,rfl⟩⟩
  have e : Nat.card (T Product) = 4 := by
    let j : K × K → T Product := fun s =>
      ⟨(dbl s.1,s.2),Prod.ext ((show ∀ t : K, dbl t + dbl t = 0 by decide) s.1) (binary s.2)⟩
    have bij : Function.Bijective j := by
      constructor
      · intro a b h
        have e : (dbl a.1,a.2) = (dbl b.1,b.2) := congrArg Subtype.val h
        exact Prod.ext (dbl_inj (congrArg Prod.fst e)) (congrArg (fun t : W × K => t.2) e)
      · intro t
        have ht := congrArg Prod.fst (show t.val + t.val = 0 from t.property)
        obtain ⟨z,hz⟩ := (show ∀ a : W, a + a = 0 → ∃ k, dbl k = a by decide) t.val.1 ht
        exact ⟨(z,t.val.2),Subtype.ext (Prod.ext hz rfl)⟩
    rw [← Nat.card_congr (Equiv.ofBijective j bij),Nat.card_prod,
        show Nat.card K = 2 from Nat.card_zmod 2]
  rw [characterCount, e] at hc
  exact ⟨by omega, (appliedGroup Product).obstructed second
    (fun h => secondFails (((appliedGroup Product).criterion second).mpr h))⟩

theorem appliedBoundary : Nat.card (liftable Control.Trivial) = 1 ∧
    ¬ Function.Surjective only.val :=
  ⟨(appliedGroup Control.Trivial).total.trans boundary.2.2.2,
    (appliedGroup Control.Trivial).zeroNotOnto only⟩

end R09
