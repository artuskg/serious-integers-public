import Mathlib

noncomputable section
namespace Eval86
abbrev k := ZMod 2
abbrev B := ZMod 4 × k
theorem hiddenDirection : ((2,0) : B) ≠ 0 ∧ ((2,0) : B) + ((2,0) : B) = 0 ∧
    ((1,0) : B) + ((1,0) : B) = ((2,0) : B) := by decide
end Eval86

namespace Eval86
open Module
universe u
variable (G : Type u) [AddCommGroup G]
def twice : G →+ G := AddMonoidHom.id G + AddMonoidHom.id G
def T : AddSubgroup G := (twice G).ker
def D : AddSubgroup G := (twice G).range
def Z : AddSubgroup G := T G ⊓ D G
abbrev Q := G ⧸ D G
abbrev X := G →+ k
instance modT : Module k (T G) :=
  AddCommGroup.zmodModule fun t => Subtype.ext (by
    rw [two_smul]
    exact t.property)
instance modQ : Module k (Q G) :=
  QuotientAddGroup.zmodModule fun x => ⟨x, (two_smul ℕ x).symm⟩
theorem scalarT (a : k) (t : T G) : a • t = a.val • t := rfl
theorem scalarQ (a : k) (q : Q G) : a • q = a.val • q := rfl
def atPoint (g : G) : Dual k (X G) where
  toFun x := x g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def ev : T G →ₗ[k] Dual k (X G) :=
  AddMonoidHom.toZModLinearMap 2 {
    toFun := fun t => atPoint G t.val
    map_zero' := by ext x; exact map_zero x
    map_add' := by intro a b; ext x; exact map_add x a.val b.val }
abbrev J := X G →ₗ[k] T G
def r₄ := Nat.log 2 (Nat.card (Z G))
variable {G}
def R (j : J G) : X G →ₗ[k] Dual k (X G) := (ev G).comp j
def A (j : J G) (x y : X G) : k := R j x y + R j y x
def Rad (j : J G) (w : X G) : Prop := ∀ x, A j w x = 0
def Same (j₁ j₂ : J G) : Prop := ∀ x, (j₁ x).val - (j₂ x).val ∈ D G
def Covered (j : J G) : Submodule k (T G) := LinearMap.range j ⊔ LinearMap.ker (ev G)
def rk {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (f : V →ₗ[k] W) := finrank k (LinearMap.range f)

structure Contract (G : Type u) [AddCommGroup G] [Finite G] : Prop where
  descent : ∃ e : X G ≃ₗ[k] Dual k (Q G), ∀ x g, e x (QuotientAddGroup.mk g) = x g
  separate : ∀ g : G, (QuotientAddGroup.mk g : Q G) ≠ 0 → ∃ x : X G, x g = 1
  kernel : ∀ t : T G, ev G t = 0 ↔ t.val ∈ D G
  counts : Nat.card (T G) = Nat.card (Q G) ∧ Nat.card (Q G) = Nat.card (X G)
  mass : 2 ^ rk (ev G) * Nat.card (Z G) = Nat.card (T G)
  hidden : Nat.card (Z G) = 2 ^ r₄ G
  evaluation : ∀ (j : J G) x y, R j x y = y (j x).val
  bound : ∀ j : J G, rk (R j) ≤ rk (ev G)
  deficit : ∀ j : J G, rk (ev G) - rk (R j) = finrank k (T G ⧸ Covered j)
  sharp : ∀ j : J G, rk (R j) = rk (ev G) ↔ Covered j = ⊤
  zero : ∀ j : J G, R j = 0 ↔ ∀ x, (j x).val ∈ D G
  radical : ∀ (j : J G) (w : X G), j w = 0 → (Rad j w ↔ ∀ x, w (j x).val = 0)
  compare : ∀ j₁ j₂ : J G, (∀ x y, R j₁ x y = R j₂ x y) ↔ Same j₁ j₂

def Goal : Prop := ∀ (G : Type u) [AddCommGroup G] [Finite G], Contract G
theorem consume (result : Goal.{u}) [Finite G] (j₁ j₂ : J G) :
    R j₁ = R j₂ ↔ Same j₁ j₂ := by
  rw [← (result G).compare]
  exact ⟨fun h x y => by rw [h], fun h => LinearMap.ext fun x => LinearMap.ext (h x)⟩

theorem four (g : B) : g ∈ T B ↔
    g = 0 ∨ g = (2,0) ∨ g = (0,1) ∨ g = (2,1) := by
  change g + g = 0 ↔ _
  revert g
  decide
theorem two (g : B) : g ∈ Z B ↔ g = 0 ∨ g = (2,0) := by
  change (g + g = 0 ∧ ∃ x : B, x + x = g) ↔ _
  revert g
  decide
theorem smallCounts : Nat.card (T B) = 4 ∧ Nat.card (Z B) = 2 := by
  change Nat.card {g : B // g + g = 0} = 4 ∧
    Nat.card {g : B // g + g = 0 ∧ ∃ x : B, x + x = g} = 2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide
def h : T B := ⟨(2,0), hiddenDirection.2.1⟩
def v : T B := ⟨(0,1), (four _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
def sndChar : X B := AddMonoidHom.snd _ _
def line (t : T B) : J B := (atPoint B v.val).smulRight t
theorem hit (t : T B) : line t sndChar = t := by
  change (1 : k) • t = t
  exact one_smul _ _
theorem onLine (t : T B) (x : X B) : line t x = 0 ∨ line t x = t := by
  change x v.val • t = 0 ∨ x v.val • t = t
  rcases (show ∀ a : k, a = 0 ∨ a = 1 by decide) (x v.val) with e|e <;> simp [e]
theorem hZero : ev B h = 0 := by
  ext x
  change x ((2,0) : B) = 0
  rw [← hiddenDirection.2.2, map_add, ZModModule.add_self]
theorem vSeen : ev B v ≠ 0 := by
  intro e
  exact one_ne_zero (show (1 : k) = 0 from DFunLike.congr_fun e sndChar)
theorem smallValues (t : T B) : ev B t = 0 ∨ ev B t = ev B v := by
  rcases (four _).mp t.property with a|a|a|a
  · left; rw [show t = 0 from Subtype.ext a, map_zero]
  · left; rw [show t = h from Subtype.ext a, hZero]
  · right; rw [show t = v from Subtype.ext a]
  · right
    rw [show t = h + v from Subtype.ext (a.trans (by decide)), map_add, hZero, zero_add]
theorem rankOne {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (f : V →ₗ[k] W) (u : V) (hu : f u ≠ 0) (ht : ∀ x, f x = 0 ∨ f x = f u) :
    rk f = 1 := by
  let b : LinearMap.range f := ⟨f u, u, rfl⟩
  apply (finrank_eq_one_iff_of_nonzero' b (fun e => hu (congrArg Subtype.val e))).mpr
  rintro ⟨_, x, rfl⟩
  rcases ht x with hx|hx
  · exact ⟨0, by rw [zero_smul]; exact Subtype.ext hx.symm⟩
  · exact ⟨1, by rw [one_smul]; exact Subtype.ext hx.symm⟩
theorem smallRank : rk (ev B) = 1 := rankOne _ v vSeen smallValues
end Eval86

namespace Eval86
theorem blindMap : line h ≠ 0 ∧ (∀ x, (line h x).val ∈ Z B) ∧ R (line h) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    have q := hit h
    rw [e] at q
    exact hiddenDirection.1 (congrArg Subtype.val q.symm)
  · intro x
    rcases onLine h x with hx|hx
    · rw [hx]; exact (Z B).zero_mem
    · rw [hx]; exact (two _).mpr (Or.inr rfl)
  · apply LinearMap.ext
    intro x
    change ev B (line h x) = 0
    rcases onLine h x with hx|hx <;> rw [hx]
    · exact map_zero _
    · exact hZero
theorem visibleMap : rk (R (line v)) = 1 ∧ ¬ Function.Surjective (line v) := by
  constructor
  · apply rankOne _ sndChar
    · change ev B (line v sndChar) ≠ 0
      rw [hit]; exact vSeen
    · intro x
      change ev B (line v x) = 0 ∨ ev B (line v x) = ev B (line v sndChar)
      rw [hit]; exact smallValues _
  · intro e
    obtain ⟨x,hx⟩ := e h
    rcases onLine v x with a|a
    · exact hiddenDirection.1 (congrArg Subtype.val (hx.symm.trans a))
    · exact (show ((2,0) : B) ≠ (0,1) by decide) (congrArg Subtype.val (hx.symm.trans a))
theorem distinctVisible :
    line v ≠ line v + line h ∧ Same (line v) (line v + line h) ∧
    R (line v) = R (line v + line h) ∧ R (line v) ≠ 0 := by
  refine ⟨fun e => blindMap.1 (add_left_cancel ((add_zero _).trans e).symm), ?_, ?_, ?_⟩
  · intro x
    change (line v x).val - ((line v x).val + (line h x).val) ∈ D B
    rw [sub_add_eq_sub_sub, sub_self, zero_sub]
    exact (D B).neg_mem (blindMap.2.1 x).2
  · apply LinearMap.ext
    intro x
    change ev B (line v x) = ev B (line v x + line h x)
    rw [map_add, show ev B (line h x) = 0 from DFunLike.congr_fun blindMap.2.2 x, add_zero]
  · intro e
    apply vSeen
    have a : ev B (line v sndChar) = 0 := DFunLike.congr_fun e sndChar
    rwa [hit] at a

abbrev U := ZMod 1
theorem trivialTest : Nat.card (T U) = 1 ∧ Nat.card (Q U) = 1 ∧
    Nat.card (X U) = 1 ∧ Nat.card (Z U) = 1 ∧ ev U = 0 ∧ rk (ev U) = 0 := by
  have : Subsingleton (Q U) := by
    constructor
    intro a b
    induction a using QuotientAddGroup.induction_on with
    | _ a =>
      induction b using QuotientAddGroup.induction_on with
      | _ b => rw [Subsingleton.elim a b]
  have : Subsingleton (X U) := ⟨fun x y => AddMonoidHom.ext fun g => by
    rw [Subsingleton.elim g 0, map_zero, map_zero]⟩
  have e : ev U = 0 := LinearMap.ext fun t => by rw [Subsingleton.elim t 0, map_zero, map_zero]
  refine ⟨Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩,
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩,
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩,
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩, e, ?_⟩
  simp [rk,e]

abbrev P := k × k
def f₁ : X P := AddMonoidHom.fst _ _
def f₂ : X P := AddMonoidHom.snd _ _
def rows : X P →ₗ[k] P := (atPoint P (1,0)).prod (atPoint P (0,1))
theorem rowFormula (x : X P) (g : P) :
    x g = g.1 * (rows x).1 + g.2 * (rows x).2 := by
  let L := x.toZModLinearMap 2
  have d : g = g.1 • ((1,0) : P) + g.2 • ((0,1) : P) := by
    ext <;> simp
  change L g = g.1 • L (1,0) + g.2 • L (0,1)
  rw [← map_smul, ← map_smul, ← map_add, ← d]
theorem rowsBijective : Function.Bijective rows := by
  constructor
  · intro x y e
    apply AddMonoidHom.ext
    intro g
    rw [rowFormula x, rowFormula y, e]
  · rintro ⟨a,b⟩
    refine ⟨a • f₁ + b • f₂, ?_⟩
    change (a * 1 + b * 0, a * 0 + b * 1) = (a,b)
    simp
def asT : P →ₗ[k] T P :=
  AddMonoidHom.toZModLinearMap 2 {
    toFun := fun g => ⟨g, ZModModule.add_self g⟩
    map_zero' := rfl
    map_add' _ _ := rfl }
theorem asTBijection : Function.Bijective asT :=
  ⟨fun _ _ e => congrArg Subtype.val e, fun t => ⟨t.val,rfl⟩⟩
def shear : P →ₗ[k] P :=
  (LinearMap.fst k k k + LinearMap.snd k k k).prod (LinearMap.snd k k k)
theorem shearBijection : Function.Bijective shear := by
  have i : Function.Involutive shear := by
    change ∀ p : P, ((p.1 + p.2) + p.2, p.2) = p
    decide
  exact i.bijective
def jI : J P := asT.comp rows
def jS : J P := asT.comp (shear.comp rows)
theorem matrices (x : X P) :
    (jI x).val = rows x ∧ (jS x).val = ((rows x).1 + (rows x).2, (rows x).2) :=
  ⟨rfl,rfl⟩
theorem bothBijective : Function.Bijective jI ∧ Function.Bijective jS :=
  ⟨asTBijection.comp rowsBijective, asTBijection.comp (shearBijection.comp rowsBijective)⟩
theorem alternatingI (x y : X P) : A jI x y = 0 := by
  change y (rows x) + x (rows y) = 0
  rw [rowFormula y, rowFormula x, mul_comm (rows y).1, mul_comm (rows y).2,
    ZModModule.add_self]
theorem alternatingShear : A jS f₁ f₂ = 1 := by
  change (0 : k) + (0 + 1) = 1
  decide
theorem excludeRankOnly : rk jI = rk jS ∧ A jI ≠ A jS := by
  constructor
  · unfold rk
    rw [LinearMap.range_eq_top.mpr bothBijective.1.2,
      LinearMap.range_eq_top.mpr bothBijective.2.2]
  · intro e
    have a := alternatingI f₁ f₂
    rw [e, alternatingShear] at a
    exact one_ne_zero a
theorem guardNecessary : Rad jI f₁ ∧ ¬ (∀ x, f₁ (jI x).val = 0) :=
  ⟨alternatingI f₁, fun e => one_ne_zero (show (1 : k) = 0 from e f₁)⟩
end Eval86

namespace Eval86
theorem dropWitness : rk (R (line h)) < rk (ev B) := by
  rw [smallRank, blindMap.2.2]
  unfold rk
  rw [LinearMap.range_zero]
  simp
theorem oddTest : Nat.card (T (ZMod 3)) = 1 ∧ ev (ZMod 3) = 0 := by
  constructor
  · change Nat.card {g : ZMod 3 // g + g = 0} = 1
    rw [Nat.card_eq_fintype_card]
    decide
  · apply LinearMap.ext
    intro t
    have eq : t = 0 := Subtype.ext <|
      (show ∀ g : ZMod 3, g + g = 0 → g = 0 by decide) t.val t.property
    rw [eq, map_zero, map_zero]
theorem concreteConsumer (result : Goal.{0}) :
    R (line v) = R (line v + line h) :=
  (consume result _ _).mpr distinctVisible.2.1
end Eval86
