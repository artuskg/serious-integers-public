import R09Evaluation86Freeze

noncomputable section
namespace Eval86
open Module
universe u
variable {G : Type u} [AddCommGroup G]

theorem kills (x : X G) : D G ≤ x.ker := by
  rintro _ ⟨a,rfl⟩
  change x (a + a) = 0
  rw [map_add, ZModModule.add_self]

def descend (x : X G) : Dual k (Q G) :=
  (QuotientAddGroup.lift (D G) x (kills x)).toZModLinearMap 2

def pull (f : Dual k (Q G)) : X G :=
  f.toAddMonoidHom.comp (QuotientAddGroup.mk' (D G))

def duality (G : Type u) [AddCommGroup G] : X G ≃ₗ[k] Dual k (Q G) where
  toFun := descend
  invFun := pull
  left_inv _ := AddMonoidHom.ext fun _ => rfl
  right_inv _ := LinearMap.ext fun q =>
    QuotientAddGroup.induction_on q fun _ => rfl
  map_add' _ _ := LinearMap.ext fun q =>
    QuotientAddGroup.induction_on q fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun q =>
    QuotientAddGroup.induction_on q fun _ => rfl

theorem descendAt (x : X G) (g : G) :
    duality G x (QuotientAddGroup.mk g) = x g := rfl

theorem distinguish (g : G) (hg : (QuotientAddGroup.mk g : Q G) ≠ 0) :
    ∃ x : X G, x g = 1 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one k hg
  exact ⟨pull f,hf⟩

theorem evKernel (t : T G) : ev G t = 0 ↔ t.val ∈ D G := by
  constructor
  · intro e
    by_contra hn
    obtain ⟨x,hx⟩ := distinguish t.val (mt (QuotientAddGroup.eq_zero_iff _).mp hn)
    have eq : x t.val = 0 := DFunLike.congr_fun e x
    exact one_ne_zero (hx.symm.trans eq)
  · exact fun ht => LinearMap.ext fun x => kills x ht

def hiddenEquiv (G : Type u) [AddCommGroup G] : LinearMap.ker (ev G) ≃ Z G where
  toFun s := ⟨s.val.val,s.val.property,(evKernel s.val).mp s.property⟩
  invFun z := ⟨⟨z.val,z.property.1⟩,(evKernel _).mpr z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem evaluate (j : J G) (x y : X G) : R j x y = y (j x).val := rfl

theorem allDoubles (j : J G) : R j = 0 ↔ ∀ x, (j x).val ∈ D G :=
  ⟨fun e x => (evKernel _).mp (DFunLike.congr_fun e x),
    fun p => LinearMap.ext fun x => (evKernel _).mpr (p x)⟩

theorem mark (j : J G) (w : X G) (hw : j w = 0) :
    Rad j w ↔ ∀ x, w (j x).val = 0 := by
  simp only [Rad, A, evaluate, hw, AddSubgroup.coe_zero, map_zero, zero_add]

theorem representatives (j₁ j₂ : J G) :
    (∀ x y, R j₁ x y = R j₂ x y) ↔ Same j₁ j₂ := by
  unfold Same
  apply forall_congr'
  intro x
  change (∀ y, ev G (j₁ x) y = ev G (j₂ x) y) ↔ (j₁ x - j₂ x).val ∈ D G
  rw [← evKernel, map_sub, sub_eq_zero]
  exact ⟨LinearMap.ext, fun e y => DFunLike.congr_fun e y⟩

theorem restrictedRange (j : J G) :
    LinearMap.range ((ev G).domRestrict (Covered j)) = LinearMap.range (R j) := by
  rw [LinearMap.range_domRestrict, Covered, Submodule.map_sup]
  have z : Submodule.map (ev G) (LinearMap.ker (ev G)) = ⊥ := by
    apply le_bot_iff.mp
    rintro _ ⟨t,ht,rfl⟩
    exact LinearMap.mem_ker.mp ht
  rw [z, sup_bot_eq, R, LinearMap.range_comp]

variable (G) [Finite G]
theorem counts : Nat.card (T G) = Nat.card (Q G) ∧ Nat.card (Q G) = Nat.card (X G) := by
  have q : Nat.card (G ⧸ T G) = Nat.card (D G) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (twice G)).toEquiv
  have p := (T G).card_eq_card_quotient_mul_card_addSubgroup
  rw [q,mul_comm] at p
  refine ⟨Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := D G))
    (p.symm.trans (D G).card_eq_card_quotient_mul_card_addSubgroup), ?_⟩
  rw [Nat.card_congr (duality G).toEquiv,
    Module.natCard_eq_pow_finrank (K := k) (V := Dual k (Q G)),
    Subspace.dual_finrank_eq, Module.natCard_eq_pow_finrank (K := k) (V := Q G)]

theorem hiddenSize : Nat.card (Z G) = 2 ^ finrank k (LinearMap.ker (ev G)) := by
  rw [← Nat.card_congr (hiddenEquiv G), Module.natCard_eq_pow_finrank (K := k),
    Nat.card_zmod]

theorem fourRank : r₄ G = finrank k (LinearMap.ker (ev G)) := by
  rw [r₄, hiddenSize, Nat.log_pow (by decide : 1 < 2)]

theorem mass : 2 ^ rk (ev G) * Nat.card (Z G) = Nat.card (T G) := by
  rw [hiddenSize, ← pow_add, rk, LinearMap.finrank_range_add_finrank_ker,
    Module.natCard_eq_pow_finrank (K := k) (V := T G), Nat.card_zmod]

theorem fullRank : rk (ev G) + r₄ G = finrank k (T G) := by
  rw [fourRank, rk, LinearMap.finrank_range_add_finrank_ker]

variable {G}
theorem coveredRank (j : J G) :
    rk (R j) + r₄ G = finrank k (Covered j) := by
  have incl : LinearMap.ker (ev G) ≤ Covered j := le_sup_right
  have h₀ := ((ev G).domRestrict (Covered j)).finrank_range_add_finrank_ker
  rw [restrictedRange, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe incl).finrank_eq] at h₀
  rw [fourRank]
  exact h₀

theorem exactRank (j : J G) :
    rk (R j) + finrank k (T G ⧸ Covered j) = rk (ev G) := by
  have c := coveredRank j
  have e := fullRank G
  have d := (Covered j).finrank_quotient_add_finrank
  omega

theorem bound (j : J G) : rk (R j) ≤ rk (ev G) :=
  (exactRank j) ▸ Nat.le_add_right _ _

theorem deficit (j : J G) : rk (ev G) - rk (R j) = finrank k (T G ⧸ Covered j) := by
  rw [← exactRank j, Nat.add_sub_cancel_left]

theorem sharp (j : J G) : rk (R j) = rk (ev G) ↔ Covered j = ⊤ := by
  constructor
  · intro e
    apply Submodule.eq_top_of_finrank_eq
    rw [← coveredRank, e, fullRank]
  · intro e
    apply Nat.add_right_cancel (m := r₄ G)
    rw [coveredRank, fullRank, e, finrank_top]

theorem solution : Goal.{u} := by
  intro G _ _
  exact {
    descent := ⟨duality G, descendAt⟩
    separate := distinguish
    kernel := evKernel
    counts := counts G
    mass := mass G
    hidden := by rw [fourRank, hiddenSize]
    evaluation := evaluate
    bound := bound
    deficit := deficit
    sharp := sharp
    zero := allDoubles
    radical := mark
    compare := representatives }
end Eval86
