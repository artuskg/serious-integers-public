import Mathlib

noncomputable section
namespace R09
universe u v

abbrev K := ZMod 2
abbrev W := ZMod 4
def red : W →+ K where
  toFun a := if a = 0 ∨ a = 2 then 0 else 1
  map_zero' := by decide
  map_add' := by decide

def dbl : K →+ W where
  toFun a := if a = 0 then 0 else 2
  map_zero' := by decide
  map_add' := by decide

variable (G : Type u) [AddCommGroup G]
abbrev X := G →+ K
def twice : G →+ G := AddMonoidHom.id G + AddMonoidHom.id G
def T : AddSubgroup G := (twice G).ker
def doubles : AddSubgroup G := (twice G).range
instance binaryT : Module K (T G) :=
  AddCommGroup.zmodModule fun x => Subtype.ext (by
    change (2 : ℕ) • x.val = 0
    rw [two_smul]
    exact x.property)

variable {G}
def Lift (b : X G) := {f : G →+ W // red.comp f = b}
def vanishes (b : X G) : Prop := ∀ t : T G, b t.val = 0
def kernels (b : X G) : Set (AddSubgroup G) :=
  Set.range fun p : Lift b => p.val.ker
def liftable (G : Type u) [AddCommGroup G] := {b : X G // Nonempty (Lift b)}

variable {S : Type v} [AddCommGroup S] [Module K S]
def L (π : S →ₗ[K] T G) (b : X G) : S →ₗ[K] K :=
  ((b.comp (T G).subtype).toZModLinearMap 2).comp π
def Q (π : S →ₗ[K] T G) (i : X G →ₗ[K] S) (b : X G) : K := L π b (i b)
def A (π : S →ₗ[K] T G) (i : X G →ₗ[K] S) (b c : X G) : K :=
  Q π i (b + c) + Q π i b + Q π i c
def rad (π : S →ₗ[K] T G) (i : X G →ₗ[K] S) : Set (X G) :=
  {b | ∀ c, A π i b c = 0}

structure GroupLaw (G : Type u) [AddCommGroup G] : Prop where
  criterion : ∀ b : X G, Nonempty (Lift b) ↔ vanishes b
  stable : ∀ (b : X G) (p : Lift b) (x : X G), red.comp (p.val + dbl.comp x) = b
  actionZero : ∀ (b : X G) (p : Lift b), p.val + dbl.comp (0 : X G) = p.val
  actionAdd : ∀ (b : X G) (p : Lift b) (x y : X G),
    p.val + dbl.comp (x + y) = p.val + dbl.comp x + dbl.comp y
  regular : ∀ (b : X G) (p q : Lift b), ∃! x : X G, p.val + dbl.comp x = q.val
  onto : ∀ (b : X G), b ≠ 0 → ∀ p : Lift b, Function.Surjective p.val
  zeroNotOnto : ∀ p : Lift (0 : X G), ¬ Function.Surjective p.val
  sameKernel : ∀ (b : X G) (p q : Lift b),
    p.val.ker = q.val.ker ↔ ∃ x : X G, (x = 0 ∨ x = b) ∧ q.val - p.val = dbl.comp x
  pairCount : ∀ (b : X G), b ≠ 0 → Nonempty (Lift b) →
    2 * Nat.card (kernels b) = Nat.card (X G)
  obstructed : ∀ (b : X G), ¬ vanishes b → Nat.card (kernels b) = 0
  total : Nat.card (liftable G) = Nat.card ↥(doubles G ⊓ T G)

structure SpaceLaw (π : S →ₗ[K] T G) (i : X G →ₗ[K] S) : Prop where
  forward : ∀ b, Nonempty (Lift b) → ∀ s, L π b s = 0
  reverse : Function.Surjective π → ∀ b, (∀ s, L π b s = 0) → Nonempty (Lift b)
  full : Function.Surjective π → ∀ b, Nonempty (Lift b) ↔ L π b = 0
  radicalZero : (0 : X G) ∈ rad π i
  radicalAdd : ∀ b ∈ rad π i, ∀ c ∈ rad π i, b + c ∈ rad π i
  character : ∀ b ∈ rad π i, ∀ c ∈ rad π i, Q π i (b+c) = Q π i b + Q π i c
  detects : ∀ b, Q π i b = 1 → ¬ Nonempty (Lift b)

def Goal : Prop :=
  (∀ (G : Type u) [AddCommGroup G] [Finite G], GroupLaw G) ∧
  (∀ (G : Type u) [AddCommGroup G] [Finite G]
    (S : Type v) [AddCommGroup S] [Module K S] [Finite S]
    (π : S →ₗ[K] T G) (i : X G →ₗ[K] S), SpaceLaw π i)

theorem consume (result : Goal.{u,v}) [Finite G] [Finite S] (π : S →ₗ[K] T G)
    (i : X G →ₗ[K] S) (b : X G) :
    (Nonempty (Lift b) → ∀ s, L π b s = 0) ∧
    (Function.Surjective π → (∀ s, L π b s = 0) → Nonempty (Lift b)) ∧
    (Q π i b = 1 → ¬ Nonempty (Lift b)) := by
  have law := result.2 G S π i
  exact ⟨law.forward b, fun h => law.reverse h b, law.detects b⟩

namespace Control
abbrev Plane := K × K
def bit : X K := AddMonoidHom.id K
def piTwo : Plane →ₗ[K] T K :=
  AddMonoidHom.toZModLinearMap 2 {
    toFun := fun s => ⟨s.2, (show ∀ x : K, x + x = 0 by decide) s.2⟩
    map_zero' := Subtype.ext rfl
    map_add' := fun _ _ => Subtype.ext rfl }
def piFour : Plane →ₗ[K] T W :=
  AddMonoidHom.toZModLinearMap 2 {
    toFun := fun s => ⟨dbl s.2, (show ∀ x : K, dbl x + dbl x = 0 by decide) s.2⟩
    map_zero' := Subtype.ext (map_zero dbl)
    map_add' := fun s t => Subtype.ext (map_add dbl s.2 t.2) }
def mark (g : G) : X G →ₗ[K] Plane :=
  AddMonoidHom.toZModLinearMap 2 {
    toFun := fun b => (b g, 0)
    map_zero' := rfl
    map_add' := fun _ _ => Prod.ext rfl (zero_add (0 : K)).symm }
def diag : X K →ₗ[K] Plane :=
  AddMonoidHom.toZModLinearMap 2 {
    toFun := fun b => (0, b 1)
    map_zero' := rfl
    map_add' := fun _ _ => Prod.ext (zero_add (0 : K)).symm rfl }

theorem bits : bit ≠ 0 ∧ red ≠ 0 ∧ dbl 1 = 2 ∧ red 1 = 1 ∧ red 2 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_, by decide, by decide, by decide⟩
  · exact one_ne_zero (α := K) (DFunLike.congr_fun h 1)
  · exact one_ne_zero (α := K) (DFunLike.congr_fun h 1)

theorem coordinates :
    mark (1 : K) bit = (1,0) ∧ mark (1 : W) red = (1,0) ∧
    (∀ s, (piTwo s).val = s.2) ∧ (∀ s, (piFour s).val = dbl s.2) ∧
    (piTwo (diag bit)).val = 1 ∧ (∀ x : W, x + x = 0 ↔ x = 0 ∨ x = 2) := by
  exact ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,rfl,by decide⟩

theorem surjTwo : Function.Surjective piTwo := fun t => ⟨(0,t.val), Subtype.ext rfl⟩
theorem surjFour : Function.Surjective piFour := by
  intro t
  have h : ∀ x : W, x + x = 0 → ∃ y : K, dbl y = x := by decide
  obtain ⟨y,hy⟩ := h t.val t.property
  exact ⟨(0,y), Subtype.ext hy⟩

theorem twoPolar :
    (∀ b : X K, Q piTwo (mark 1) b = 0) ∧
    (∀ b c : X K, A piTwo (mark 1) b c = 0) ∧
    (∀ s, L piTwo bit s = s.2) ∧ L piTwo bit (0,1) = 1 := by
  have h : ∀ b : X K, Q piTwo (mark 1) b = 0 := fun b => map_zero b
  exact ⟨h, fun b c => by simp [A,h], fun _ => rfl, rfl⟩

theorem fourPolar :
    (∀ b : X W, Q piFour (mark 1) b = 0) ∧
    (∀ b c : X W, A piFour (mark 1) b c = 0) ∧
    (∀ s, L piFour red s = 0) := by
  have h : ∀ b : X W, Q piFour (mark 1) b = 0 := by
    intro b
    change b (dbl 0) = 0
    rw [map_zero, map_zero]
  exact ⟨h, fun b c => by simp [A,h], fun s =>
    (show ∀ t : K, red (dbl t) = 0 by decide) s.2⟩

theorem noTwo : ¬ Nonempty (Lift bit) := by
  rintro ⟨p⟩
  have e : p.val 1 + p.val 1 = 0 := by
    rw [← map_add, show (1 : K) + 1 = 0 by decide, map_zero]
  have hh : red (p.val 1) = 1 := DFunLike.congr_fun p.property 1
  exact (show ∀ a : W, a + a = 0 → red a ≠ 1 by decide) _ e hh

def idFour : Lift red := ⟨AddMonoidHom.id W, rfl⟩
theorem yesFour : Nonempty (Lift red) ∧ Function.Surjective idFour.val :=
  ⟨⟨idFour⟩, fun x => ⟨x,rfl⟩⟩

theorem falsePositive :
    ¬ Function.Surjective (0 : Plane →ₗ[K] T K) ∧
    L (0 : Plane →ₗ[K] T K) bit = 0 ∧ ¬ Nonempty (Lift bit) := by
  refine ⟨?_, LinearMap.ext fun _ => rfl, noTwo⟩
  intro h
  obtain ⟨s,hs⟩ := h (piTwo (0,1))
  exact zero_ne_one (α := K) (congrArg Subtype.val hs)

theorem positiveRadical :
    bit ∈ rad piTwo diag ∧ Q piTwo diag bit = 1 ∧ ¬ Nonempty (Lift bit) := by
  refine ⟨?_, rfl, noTwo⟩
  intro c
  have e : ∀ b : X K, Q piTwo diag b = b 1 := by
    intro b
    change b (b 1) = b 1
    rcases (show ∀ a : K, a = 0 ∨ a = 1 by decide) (b 1) with h|h
    · rw [h,map_zero]
    · rw [h,h]
  simp only [A,e,AddMonoidHom.add_apply]
  exact (show ∀ a b : K, a + b + a + b = 0 by decide) _ _

abbrev Product := W × K
def first : Product →+ W := AddMonoidHom.fst W K
def second : X Product := AddMonoidHom.snd W K
def proj : X Product := red.comp first
def twist : Product →+ W := first + dbl.comp second

theorem secondFails : ¬ Nonempty (Lift second) := by
  rintro ⟨p⟩
  apply noTwo
  exact ⟨⟨p.val.comp (AddMonoidHom.inr W K), AddMonoidHom.ext fun x =>
    DFunLike.congr_fun p.property (0,x)⟩⟩

theorem productKernels :
    first.ker ≠ twist.ker ∧
    ∀ H, H ∈ kernels proj ↔ H = first.ker ∨ H = twist.ker := by
  have ft : red.comp twist = proj := by
    ext z
    exact (show ∀ a : W, ∀ t : K, red (a + dbl t) = red a by decide) z.1 z.2
  refine ⟨?_, fun H => ⟨?_,?_⟩⟩
  · intro h
    have e : ((0,1) : Product) ∈ first.ker := rfl
    rw [h] at e
    exact (show twist (0,1) ≠ 0 by decide) e
  · rintro ⟨p,rfl⟩
    have at0 : p.val (0,0) = 0 := map_zero p.val
    have at2 : p.val (2,0) = 2 := by
      have h : red (p.val (1,0)) = 1 := DFunLike.congr_fun p.property (1,0)
      rw [show ((2,0) : Product) = (1,0) + (1,0) by decide, map_add]
      exact (show ∀ x : W, red x = 1 → x + x = 2 by decide) _ h
    have at1 : red (p.val (0,1)) = 0 := DFunLike.congr_fun p.property (0,1)
    have law : ∀ (x : W) (y : K), p.val (x,y) = 0 ↔ x + p.val (0,y) = 0 := by
      intro x y
      have hh : red (p.val (0,y)) = 0 := DFunLike.congr_fun p.property (0,y)
      have hx : red (p.val (x,0)) = red x := DFunLike.congr_fun p.property (x,0)
      have hx0 : x = 0 → p.val (x,0) = 0 := by rintro rfl; exact at0
      have hx2 : x = 2 → p.val (x,0) = 2 := by rintro rfl; exact at2
      rw [show ((x,y) : Product) = (x,0) + (0,y) by simp, map_add]
      exact (show ∀ a b c : W, red c = 0 → red b = red a → (a = 0 → b = 0) →
        (a = 2 → b = 2) → (b + c = 0 ↔ a + c = 0) by decide) _ _ _ hh hx hx0 hx2
    rcases (show ∀ a : W, red a = 0 → a = 0 ∨ a = 2 by decide) _ at1 with h|h
    · left
      apply AddSubgroup.ext
      rintro ⟨x,y⟩
      have hy : p.val (0,y) = 0 := by
        rcases (show ∀ t : K, t = 0 ∨ t = 1 by decide) y with rfl|rfl <;> assumption
      change p.val (x,y) = 0 ↔ x = 0
      rw [law,hy,add_zero]
    · right
      apply AddSubgroup.ext
      rintro ⟨x,y⟩
      have hy : p.val (0,y) = dbl y := by
        rcases (show ∀ t : K, t = 0 ∨ t = 1 by decide) y with rfl|rfl
        · exact at0
        · exact h
      change p.val (x,y) = 0 ↔ x + dbl y = 0
      rw [law,hy]
  · rintro (rfl|rfl)
    · exact ⟨⟨first,rfl⟩, rfl⟩
    · exact ⟨⟨twist,ft⟩, rfl⟩

abbrev Trivial := ZMod 1
def only : Lift (0 : X Trivial) := ⟨0, AddMonoidHom.ext fun _ => map_zero red⟩
theorem boundary :
    (∀ p : Lift (0 : X Trivial), p = only) ∧ ¬ Function.Surjective only.val ∧
    Nat.card (liftable Trivial) = 1 ∧ Nat.card ↥(doubles Trivial ⊓ T Trivial) = 1 := by
  have uniq : ∀ b : X Trivial, b = 0 := by
    intro b
    ext x
    rw [Subsingleton.elim x 0]
    exact map_zero b
  have : Unique (liftable Trivial) :=
    ⟨⟨⟨0,⟨only⟩⟩⟩,fun b => Subtype.ext (uniq b.val)⟩
  refine ⟨?_,?_,Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩,?_⟩
  · intro p
    apply Subtype.ext
    ext x
    rw [Subsingleton.elim x 0]
    exact map_zero p.val
  · intro h
    obtain ⟨x,hx⟩ := h 1
    exact (show (0 : W) ≠ 1 by decide) hx
  · exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨0⟩⟩

end Control
end R09
