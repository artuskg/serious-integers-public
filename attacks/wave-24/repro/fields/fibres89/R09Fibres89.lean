import R09Fibres89Freeze

noncomputable section
open Module Eval86
universe u v
namespace Fibres89
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {G : Type u} [AddCommGroup G] {C : Labels.{u,v} G}

def project (j : J G) (w : W G) : Up j w →ₗ[k] D₀ j w :=
  Radical86.projectKernel (R j) w.val

theorem project_onto (j : J G) (w : W G) : Function.Surjective (project j w) := by
  rintro ⟨q,hq⟩
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨⟨x,(Radical86.evaluate (R j) w.val x).symm.trans hq⟩,rfl⟩

theorem project_eq (j : J G) (w : W G) (x y : Up j w) :
    project j w x = project j w y ↔ x.val - y.val ∈ spanW w := by
  rw [Subtype.ext_iff]
  exact Submodule.Quotient.eq _

theorem classes (j : J G) (w : W G) : Canonical j w :=
  ⟨fun _ => rfl,rfl,Radical86.included (R j) w.val,project j w,project_onto j w,
    fun _ => rfl,project_eq j w⟩

variable {j : J G} {F : Rel C}

def selected (a : Valid j F) (w : W G) (c : C w) : Up j w :=
  ⟨(a.existsRep w c).choose,a.inside w c _ (a.existsRep w c).choose_spec⟩

theorem selectedRep (a : Valid j F) (w : W G) (c : C w) :
    F w c (selected a w c).val := (a.existsRep w c).choose_spec

def embed (a : Valid j F) (w : W G) : C w ↪ D₀ j w where
  toFun c := project j w (selected a w c)
  inj' := fun c b h => (a.exactPair w c b _ _ (selectedRep a w c)
    (selectedRep a w b)).mpr ((project_eq j w _ _).mp h)

theorem represented (a : Valid j F) (w : W G) (c : C w) (x : X G) (hx : F w c x) :
    (embed a w c).val = Submodule.Quotient.mk x :=
  (Submodule.Quotient.eq _).mpr ((a.exactPair w c c _ _ (selectedRep a w c) hx).mp rfl)

theorem image (a : Valid j F) (w : W G) : Set.range (embed a w) = {z | Hit j F w z} := by
  ext z
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c,_,selectedRep a w c,rfl⟩
  · rintro ⟨c,x,hx,e⟩
    exact ⟨c,Subtype.ext ((represented a w c x hx).trans e.symm)⟩

theorem onto_iff (a : Valid j F) (w : W G) : Function.Surjective (embed a w) ↔ Full j F w := by
  constructor
  · intro h x hx
    obtain ⟨c,e⟩ := h (project j w ⟨x,hx⟩)
    exact ⟨c,_,selectedRep a w c,(project_eq j w ⟨x,hx⟩ (selected a w c)).mp e.symm⟩
  · intro h z
    obtain ⟨x,rfl⟩ := project_onto j w z
    obtain ⟨c,y,hy,e⟩ := h x.val x.property
    exact ⟨c,Subtype.ext ((represented a w c y hy).trans ((Submodule.Quotient.eq _).mpr e).symm)⟩

theorem identify (a : Valid j F) (w : W G) : Identify j F w := by
  refine ⟨embed a w, represented a w,image a w,onto_iff a w,?_,?_⟩
  · intro f hf p hp
    have eq : (fun c => p (f c)) = ⇑(embed a w) :=
      funext fun c => Subtype.ext ((hp (f c)).trans (represented a w c _ (hf c)).symm)
    exact ⟨eq,congrArg Set.range eq⟩
  · intro b hb
    exact funext fun c => Subtype.ext (hb c _ (selectedRep a w c))

theorem converseData (q : ∀ w, Up j w → C w) (a : ExactMap j q) :
    Valid j (graphOf j q) ∧ Complete j (graphOf j q) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro w c
    obtain ⟨z,hz⟩ := (a w).1 c
    exact ⟨z.val,z,rfl,hz⟩
  · rintro w c x ⟨z,rfl,_⟩
    exact z.property
  · rintro w c b x y ⟨z,rfl,rfl⟩ ⟨t,rfl,rfl⟩
    exact (a w).2 z t
  · intro w x hx
    exact ⟨_,x,⟨⟨x,hx⟩,rfl,rfl⟩,by rw [sub_self]; exact Submodule.zero_mem _⟩

variable [Finite G]

theorem partition (a : Valid j F) (w : W G) :
    Nat.card (C w) + Nat.card (Miss j F w) = Nat.card (D₀ j w) := by
  classical
  have : Finite (D₀ j w) := Module.finite_of_finite k
  have e := Nat.card_congr (Equiv.ofInjective (embed a w) (embed a w).injective)
  rw [image a w] at e
  rw [e]
  have b := Nat.card_congr (Equiv.sumCompl (Hit j F w))
  rw [Nat.card_sum] at b
  exact b

theorem nothing (a : Valid j F) (w : W G) : Nat.card (Miss j F w) = 0 ↔ Full j F w := by
  classical
  have : Finite (D₀ j w) := Module.finite_of_finite k
  rw [← onto_iff a w]
  constructor
  · intro hz z
    change z ∈ Set.range (embed a w)
    rw [image a w]
    by_contra h
    have hp : 0 < Nat.card (Miss j F w) := Nat.card_pos_iff.mpr ⟨⟨⟨z,h⟩⟩,inferInstance⟩
    exact hp.ne' hz
  · intro surj
    have : IsEmpty (Miss j F w) := by
      refine ⟨fun z => z.property ?_⟩
      change z.val ∈ {y | Hit j F w y}
      rw [← image a w]
      exact surj _
    exact Nat.card_of_isEmpty

theorem sumPartition (a : Valid j F) :
    N C + M j F = Radical86.total (Radical86.kernels (R j)) := by
  unfold N M Radical86.total
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => partition a w

theorem noLoss (a : Valid j F) : M j F = 0 ↔ Complete j F := by
  unfold M Radical86.total
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  exact ⟨fun h w => (nothing a w).mp (h w (by simp [Radical86.marks])),
    fun h w _ => (nothing a w).mpr (h w)⟩

theorem doubleRank (j : J G) : Radical86.s (R j) ≤ 2 * rk (R j) := by
  have hin : LinearMap.range (R j).flip ≤ LinearMap.range (R j).dualMap := by
    rintro _ ⟨x,rfl⟩
    exact ⟨Dual.eval k (X G) x,rfl⟩
  have h₁ := Submodule.finrank_mono hin
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range] at h₁
  have h₂ := Submodule.finrank_mono (LinearMap.range_add_le (R j) (R j).flip)
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (R j)) (LinearMap.range (R j).flip)
  rw [two_mul]
  exact h₂.trans ((Nat.le.intro h₃).trans (Nat.add_le_add_left h₁ _))

theorem balance (j : J G) : rk (R j) + deficit j + r₄ G = dimX G := by
  have evs := Eval86.applied G
  obtain ⟨hle,hd,_⟩ := Eval86.useDeficit j
  have cover : rk (R j) + deficit j = rk (ev G) := by
    change rk (R j) + finrank k (T G ⧸ (LinearMap.range j ⊔ LinearMap.ker (ev G))) = _
    rw [← hd,Nat.add_sub_of_le hle]
  rw [cover]
  apply Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))
  change 2 ^ (rk (ev G) + r₄ G) = 2 ^ dimX G
  rw [pow_add, ← evs.hidden, evs.mass, evs.counts.1, evs.counts.2]
  exact Radical86.bits (X G)

theorem bounds (j : J G) : Bounds j := by
  have b := balance j
  have s := doubleRank j
  have d : Radical86.s (R j) + 2 * (deficit j + r₄ G) ≤ 2 * dimX G := by omega
  have f : low j ≤ dimX G - Radical86.s (R j) := by unfold low; omega
  refine ⟨Radical86.bits (X G), b, d, Radical86.nullity (R j), f,
    Radical86.largeCount (R j), ?_⟩
  intro h
  have hp : 0 < Radical86.L (R j) := by
    rw [Radical86.largeCount]
    exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (lt_of_lt_of_le h f).ne')
  obtain ⟨w,hw⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨w,hw,fun x => DFunLike.congr_fun (LinearMap.mem_ker.mp hw) x⟩

theorem hidden (j j' : J G) (a : ∀ x, (j x).val - (j' x).val ∈ D G) : Invariant j j' := by
  have e := (Eval86.twoMaps j j').mpr a
  refine ⟨e,?_,by rw [e],by unfold ceiling4 largeN; rw [e]⟩
  intro w
  have b : Up j w = Up j' w := by
    change Radical86.upstairs (R j) w.val = Radical86.upstairs (R j') w.val
    rw [e]
  exact ⟨b,by rw [b],by unfold D₀; rw [e]⟩

theorem ordinary [∀ w, Finite (C w)] (a : Valid j F) : Price j F := by
  have split := sumPartition a
  have no := noLoss a
  obtain ⟨price,le,eq⟩ := Radical86.Applied.identityFamily (R j)
  have hs : Radical86.h (X G) = sizeX G := (Radical86.bits (X G)).symm
  rw [hs, Radical86.largeCount] at price
  rw [hs] at le eq
  have id : 4 * (N C + M j F) = ceiling4 j := by rw [split]; exact price
  have sharp : 4 * N C = ceiling4 j ↔ Complete j F := by rw [← no]; omega
  change Radical86.total (Radical86.kernels (R j)) ≤ coarse G / 2 at le
  change Radical86.total (Radical86.kernels (R j)) = coarse G / 2 ↔ _ at eq
  have even : coarse G % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_pred_self (sizeX G))
  refine ⟨identify a, partition a, split, no, id, by omega, sharp, by omega, ?_, ?_⟩
  · rw [← no,← eq]
    omega
  · intro _ all
    rw [sharp.mpr all]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (bounds j).forced) 1) _)

theorem solution : Goal.{u,v} := by
  intro H _ _ j
  refine ⟨classes j, bounds j,hidden j,fun _ _ _ a => ordinary a,?_⟩
  intro B _ q a
  obtain ⟨v₀,c⟩ := converseData q a
  have p := ordinary v₀
  exact ⟨v₀,c,p,p.sharpIff.mpr c⟩
end Fibres89
