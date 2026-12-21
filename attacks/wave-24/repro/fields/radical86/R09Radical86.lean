import R09Radical86Freeze

noncomputable section
open Module
universe u v
namespace Radical86
variable {V : Type u} [AddCommGroup V] [Module k V] (R : Form V)

theorem swap : Symmetric (A R) := fun x y => add_comm (R x y) (R y x)

theorem diag (x : V) : A R x x = 0 := CharTwo.add_self_eq_zero (R x x)

theorem evaluate (w x : V) : down R w (Submodule.Quotient.mk x) = A R x w :=
  CharTwo.sub_eq_add (R x w) (R w x)

theorem included (w : V) : line w ≤ upstairs R w :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr (diag R w)

theorem columnZero (w : V) : w ∈ rad R ↔ ∀ x, A R x w = 0 := by
  rw [rad, LinearMap.mem_ker, LinearMap.ext_iff]
  exact forall_congr' fun x => by rw [swap R w x, LinearMap.zero_apply]

theorem balanced (w : V) : w ∈ rad R ↔ ∀ x, R x w = R w x := by
  rw [columnZero]
  exact forall_congr' fun x => by
    change R x w + R w x = 0 ↔ _
    rw [← CharTwo.sub_eq_add, sub_eq_zero]

theorem downZero (w : V) : w ∈ rad R ↔ down R w = 0 := by
  rw [columnZero, LinearMap.ext_iff]
  constructor
  · intro hp q
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (evaluate R w x).trans (hp x)
  · exact fun hp x => (evaluate R w x).symm.trans (hp (Submodule.Quotient.mk x))

theorem allIff : (∀ w : Mark V, w.val ∈ rad R) ↔ Symmetric R := by
  constructor
  · intro ha x y
    by_cases hy : y = 0
    · simp [hy]
    exact (balanced R y).mp (ha ⟨y,hy⟩) x
  · exact fun hs w => (balanced R w.val).mpr fun x => hs x w.val

def projectKernel (w : V) : upstairs R w →ₗ[k] K R w :=
  (((line w).mkQ).comp (upstairs R w).subtype).codRestrict (K R w)
    (fun x => (evaluate R w x.val).trans x.property)

theorem projectKer (w : V) : LinearMap.ker (projectKernel R w) = inside R w := by
  ext x
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  exact Submodule.Quotient.mk_eq_zero (line w)

def compareMap (w : V) : (upstairs R w ⧸ inside R w) →ₗ[k] K R w :=
  (inside R w).liftQ (projectKernel R w) (projectKer R w).ge

theorem compareBijective (w : V) : Function.Bijective (compareMap R w) := by
  refine ⟨LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot _ _ (projectKer R w).ge (projectKer R w).le), ?_⟩
  rintro ⟨q,hq⟩
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hx : x ∈ upstairs R w := (evaluate R w x).symm.trans hq
  exact ⟨Submodule.Quotient.mk (⟨x,hx⟩ : upstairs R w), rfl⟩

def kernelEquiv (w : V) : (upstairs R w ⧸ inside R w) ≃ₗ[k] K R w :=
  LinearEquiv.ofBijective (compareMap R w) (compareBijective R w)

theorem kernelEquiv_mk (w : V) (x : upstairs R w) :
    (kernelEquiv R w (Submodule.Quotient.mk x)).val = Submodule.Quotient.mk x.val := rfl

-- Restrict to the kernel of one nonzero row. Its radical gains exactly the pivot line.
def hyper (e : V) := LinearMap.ker (A R e)
def cut (e : V) : Form (hyper R e) :=
  R.compl₁₂ (hyper R e).subtype (hyper R e).subtype

theorem cutRad (e y : V) (hy : A R e y = 1) :
    (rad (cut R e)).map (hyper R e).subtype = rad R ⊔ line e := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    let a := A R x.val y
    refine Submodule.mem_sup.mpr ⟨x.val - a • e, ?_, a • e,
      Submodule.mem_span_singleton.mpr ⟨a,rfl⟩, sub_add_cancel _ _⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    have hz : z - A R e z • y ∈ hyper R e := by
      change A R e (z - A R e z • y) = 0
      rw [map_sub, map_smul, hy, smul_eq_mul, mul_one, sub_self]
    have hz' : A R x.val (z - A R e z • y) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp hx) ⟨_,hz⟩
    rw [map_sub, map_smul, smul_eq_mul, mul_comm] at hz'
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    exact hz'
  · refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    · intro x hx
      have hx' := (columnZero R x).mp hx
      refine ⟨⟨x,hx' e⟩, (columnZero (cut R e) _).mpr ?_, rfl⟩
      exact fun z => hx' z.val
    · refine ⟨⟨e,diag R e⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      exact LinearMap.ext fun z => z.property

variable [FiniteDimensional k V]

theorem nullity : s R + finrank k (rad R) = d V :=
  (A R).finrank_range_add_finrank_ker

theorem rankBound : s R ≤ d V := (nullity R) ▸ Nat.le_add_right _ _

theorem cutLoss (e : V) (he : A R e ≠ 0) : s R = s (cut R e) + 2 := by
  obtain ⟨y,hy⟩ := LinearMap.surjective he 1
  have ne : e ≠ 0 := fun hz => he (hz ▸ map_zero (A R))
  have hd : Disjoint (rad R) (line e) :=
    Submodule.disjoint_span_singleton_of_notMem (show e ∉ rad R from he)
  have dr : finrank k (rad (cut R e)) = finrank k (rad R) + 1 := by
    rw [← Submodule.finrank_map_subtype_eq (hyper R e), cutRad R e y hy]
    have dim := Submodule.finrank_sup_add_finrank_inf_eq (rad R) (line e)
    rw [hd.eq_bot, finrank_bot, add_zero, line, finrank_span_singleton ne] at dim
    exact dim
  have du : d (hyper R e) + 1 = d V := Module.Dual.finrank_ker_add_one_of_ne_zero he
  have h₁ := nullity R
  have h₂ := nullity (cut R e)
  omega

theorem parityAt (n : ℕ) : ∀ (W : Type u) [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (B : Form W), d W = n → Even (s B) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ B hn
    by_cases hB : ∀ x, A B x = 0
    · have z : A B = 0 := LinearMap.ext hB
      rw [s, z, LinearMap.range_zero, finrank_bot]
      exact ⟨0, rfl⟩
    push Not at hB
    obtain ⟨e,he⟩ := hB
    have du : d (hyper B e) + 1 = d W := Module.Dual.finrank_ker_add_one_of_ne_zero he
    have q := ih (d (hyper B e)) (by omega) (hyper B e) (cut B e) rfl
    rw [cutLoss B e he]
    exact q.add even_two

theorem parity : Even (s R) := parityAt (d V) V R rfl

theorem bits (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W] :
    Nat.card W = 2 ^ finrank k W := by
  rw [Module.natCard_eq_pow_finrank (K := k), Nat.card_zmod]

theorem priceLine (w : V) (hw : w ≠ 0) : Nat.card (line w) = 2 := by
  rw [bits, line, finrank_span_singleton hw, pow_one]

theorem quotientDim (w : V) (hw : w ≠ 0) : finrank k (Q w) + 1 = d V := by
  have hq := (line w).finrank_quotient_add_finrank
  rw [show finrank k (line w) = 1 from finrank_span_singleton hw] at hq
  exact hq

theorem largePrice (w : V) (hw : w ≠ 0) (hr : w ∈ rad R) :
    finrank k (K R w) + 1 = d V ∧ 2 * Nat.card (K R w) = h V := by
  have hd : finrank k (K R w) + 1 = d V := by
    rw [K, (downZero R w).mp hr, LinearMap.ker_zero, finrank_top]
    exact quotientDim w hw
  exact ⟨hd, by rw [bits, h, ← hd, pow_succ']⟩

theorem smallPrice (w : V) (hw : w ≠ 0) (hr : w ∉ rad R) :
    2 ≤ d V ∧ finrank k (K R w) + 2 = d V ∧ 4 * Nat.card (K R w) = h V := by
  have hd : finrank k (K R w) + 1 = finrank k (Q w) :=
    Module.Dual.finrank_ker_add_one_of_ne_zero (mt (downZero R w).mpr hr)
  have hq := quotientDim w hw
  have he : finrank k (K R w) + 2 = d V := by omega
  refine ⟨by omega, he, ?_⟩
  rw [bits, h, ← he, add_comm, pow_add]
  rfl

theorem numMarks (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W] :
    Nat.card (Mark W) = 2 ^ finrank k W - 1 := by
  classical
  have : Finite W := Module.finite_of_finite k
  let _ : Fintype W := Fintype.ofFinite W
  rw [← bits W, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_compl (fun x : W => x = 0)).trans
    (congrArg (Fintype.card W - ·) (Fintype.card_subtype_eq (0 : W)))

def largeEquiv : Large R ≃ Mark (rad R) where
  toFun w := ⟨⟨w.val.val,w.property⟩, fun e => w.val.property (congrArg Subtype.val e)⟩
  invFun w := ⟨⟨w.val.val,fun e => w.property (Subtype.ext e)⟩,w.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem largeCount : L R = 2 ^ (d V - s R) - 1 := by
  have bound := rankBound R
  have hd := nullity R
  have hr : d V - s R = finrank k (rad R) := by omega
  rw [L, Nat.card_congr (largeEquiv R), numMarks, hr]

theorem oddLarge (ho : Odd (d V)) : 0 < L R := by
  have le := rankBound R
  have even := Nat.even_iff.mp (parity R)
  have odd := Nat.odd_iff.mp ho
  have lt : s R < d V := by omega
  rw [largeCount]
  exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))

theorem marksCard : (marks V).card = h V - 1 := by
  classical
  have : Finite V := Module.finite_of_finite k
  let _ : Fintype (Mark V) := Fintype.ofFinite (Mark V)
  rw [Controls.full, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact numMarks V

theorem priceSum (B : Form V) (C : Mark V → Type v) [∀ w, AddCommGroup (C w)] [∀ w, Module k (C w)]
    (e : ∀ w, C w ≃ₗ[k] K B w.val) :
    4 * total C = h V * ((h V - 1) + L B) ∧
    total C ≤ h V * (h V - 1) / 2 ∧
    (total C = h V * (h V - 1) / 2 ↔ Symmetric B) := by
  classical
  have : Finite V := Module.finite_of_finite k
  let _ : Fintype (Mark V) := Fintype.ofFinite (Mark V)
  let p := fun w : Mark V => w.val ∈ rad B
  have hc : ((marks V).filter p).card = L B := by
    unfold L Large
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Controls.full]
  have hm : L B ≤ h V - 1 := by
    rw [← hc, ← marksCard (V := V)]
    exact Finset.card_filter_le _ _
  have hall : L B = h V - 1 ↔ Symmetric B := by
    rw [← hc, ← marksCard (V := V), Finset.card_filter_eq_iff, ← allIff B]
    simp [p, Controls.full]
  have point (w : Mark V) :
      4 * Nat.card (C w) = h V * (1 + if p w then 1 else 0) := by
    rw [Nat.card_congr (e w).toEquiv]
    by_cases hw : p w
    · simp only [hw, ↓reduceIte]
      have hp := (largePrice B w.val w.property hw).2
      omega
    · simpa [hw] using (smallPrice B w.val w.property hw).2.2
  have formula : 4 * total C = h V * ((h V - 1) + L B) := by
    unfold total
    rw [Finset.mul_sum]
    simp_rw [point]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole, hc,
      Finset.sum_const, marksCard]
    simp
  have hp : 0 < h V := by unfold h; positivity
  have prod := Nat.mul_le_mul_left (h V) hm
  have half := Nat.even_iff.mp (Nat.even_mul_pred_self (h V))
  rw [mul_add] at formula
  refine ⟨by rw [mul_add]; exact formula, by omega, ?_⟩
  rw [← hall]
  constructor
  · intro equality
    exact Nat.eq_of_mul_eq_mul_left hp (by omega)
  · intro equality
    rw [equality] at formula
    omega

theorem solve : Contract.{u,v} := by
  intro W _ _ _ B
  exact ⟨swap B, diag B, parity B, nullity B, rankBound B, evaluate B, included B,
    fun w => ⟨kernelEquiv B w,kernelEquiv_mk B w⟩, balanced B, downZero B,
    priceLine, largePrice B, smallPrice B, largeCount B, oddLarge B, allIff B, priceSum B⟩
end Radical86
