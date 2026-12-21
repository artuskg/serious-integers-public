import R09Evaluation86Apply
import R09Radical86Apply

noncomputable section
open Module Eval86
universe u v
namespace Fibres89
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {G : Type u} [AddCommGroup G]
abbrev W (G : Type u) [AddCommGroup G] := Radical86.Mark (X G)
abbrev spanW (w : W G) := Radical86.line w.val
abbrev D₀ (j : J G) (w : W G) := ↥(Radical86.K (R j) w.val)
def sign (j : J G) (w : W G) : X G →ₗ[k] k :=
  (R j).flip w.val + atPoint G (j w.val).val
def Up (j : J G) (w : W G) := LinearMap.ker (sign j w)
def Canonical (j : J G) (w : W G) : Prop :=
  (∀ x, sign j w x = w.val (j x).val + x (j w.val).val) ∧
  Up j w = Radical86.upstairs (R j) w.val ∧ spanW w ≤ Up j w ∧
  ∃ p : Up j w →ₗ[k] D₀ j w, Function.Surjective p ∧
    (∀ x, (p x).val = Submodule.Quotient.mk x.val) ∧
    (∀ x y, p x = p y ↔ x.val - y.val ∈ spanW w)

abbrev Labels (G : Type u) [AddCommGroup G] := W G → Type v
abbrev Rel (C : Labels G) := ∀ w : W G, C w → X G → Prop
variable {C : Labels.{u,v} G}
structure Valid (j : J G) (F : Rel C) : Prop where
  existsRep : ∀ w c, ∃ x, F w c x
  inside : ∀ w c x, F w c x → x ∈ Up j w
  exactPair : ∀ w c b x y, F w c x → F w b y → (c = b ↔ x - y ∈ spanW w)

def Full (j : J G) (F : Rel C) (w : W G) : Prop :=
  ∀ x ∈ Up j w, ∃ c y, F w c y ∧ x - y ∈ spanW w
def Complete (j : J G) (F : Rel C) := ∀ w, Full j F w
def Hit (j : J G) (F : Rel C) (w : W G) (z : D₀ j w) : Prop :=
  ∃ c x, F w c x ∧ z.val = Submodule.Quotient.mk x
abbrev Miss (j : J G) (F : Rel C) (w : W G) := {z : D₀ j w // ¬ Hit j F w z}

def Identify (j : J G) (F : Rel C) (w : W G) : Prop :=
  ∃ e : C w ↪ D₀ j w,
    (∀ c x, F w c x → (e c).val = Submodule.Quotient.mk x) ∧
    (Set.range e = {z | Hit j F w z}) ∧
    (Function.Surjective e ↔ Full j F w) ∧
    (∀ f : C w → Up j w, (∀ c, F w c (f c).val) →
      ∀ p : Up j w →ₗ[k] D₀ j w, (∀ x, (p x).val = Submodule.Quotient.mk x.val) →
      (fun c => p (f c)) = ⇑e ∧ Set.range (fun c => p (f c)) = Set.range e) ∧
    (∀ b : C w → D₀ j w, (∀ c x, F w c x → (b c).val = Submodule.Quotient.mk x) →
      b = ⇑e)
def ExactMap (j : J G) (q : ∀ w, Up j w → C w) : Prop :=
  ∀ w, Function.Surjective (q w) ∧
    ∀ x y, q w x = q w y ↔ x.val - y.val ∈ spanW w
def graphOf (j : J G) (q : ∀ w, Up j w → C w) : Rel C :=
  fun w c x => ∃ z : Up j w, z.val = x ∧ q w z = c

scoped instance finiteChars (H : Type u) [AddCommGroup H] [Finite H] : Finite (X H) :=
  Finite.of_injective (fun x : X H => (x : H → k)) (fun _ _ e => DFunLike.coe_injective e)

variable [Finite G]
def dimX (G : Type u) [AddCommGroup G] := finrank k (X G)
def sizeX (G : Type u) [AddCommGroup G] := Nat.card (X G)
def deficit (j : J G) := finrank k (T G ⧸ Covered j)
def low (j : J G) := 2 * (deficit j + r₄ G) - dimX G
def largeN (j : J G) := 2 ^ (dimX G - Radical86.s (R j)) - 1
def ceiling4 (j : J G) := sizeX G * ((sizeX G - 1) + largeN j)
def coarse (G : Type u) [AddCommGroup G] := sizeX G * (sizeX G - 1)
def N (C : Labels G) := Radical86.total C
def M (j : J G) (F : Rel C) := Radical86.total (Miss j F)

structure Bounds (j : J G) : Prop where
  size : sizeX G = 2 ^ dimX G
  rank : rk (R j) + deficit j + r₄ G = dimX G
  symRank : Radical86.s (R j) + 2 * (deficit j + r₄ G) ≤ 2 * dimX G
  nullity : Radical86.s (R j) + finrank k (Radical86.rad (R j)) = dimX G
  forced : low j ≤ dimX G - Radical86.s (R j)
  marks : Radical86.L (R j) = largeN j
  positive : 0 < low j → ∃ w : W G, w.val ∈ Radical86.rad (R j) ∧ Rad j w.val

structure Price (j : J G) (F : Rel C) : Prop where
  identify : ∀ w, Identify j F w
  localCount : ∀ w, Nat.card (C w) + Nat.card (Miss j F w) = Nat.card (D₀ j w)
  split : N C + M j F = Radical86.total (Radical86.kernels (R j))
  nothingMissing : M j F = 0 ↔ Complete j F
  identity : 4 * (N C + M j F) = ceiling4 j
  sharp : 4 * N C ≤ ceiling4 j
  sharpIff : 4 * N C = ceiling4 j ↔ Complete j F
  uniform : 2 * N C ≤ coarse G
  uniformIff : 2 * N C = coarse G ↔ Complete j F ∧ Radical86.Symmetric (R j)
  lower : 0 < low j → Complete j F →
    sizeX G * ((sizeX G - 1) + (2 ^ low j - 1)) ≤ 4 * N C

def Invariant (j j' : J G) : Prop :=
  R j = R j' ∧ (∀ w, Up j w = Up j' w ∧ Nat.card (Up j w) = Nat.card (Up j' w) ∧
    Nat.card (D₀ j w) = Nat.card (D₀ j' w)) ∧
  Radical86.total (Radical86.kernels (R j)) =
    Radical86.total (Radical86.kernels (R j')) ∧ ceiling4 j = ceiling4 j'

structure Laws (j : J G) : Prop where
  classes : ∀ w, Canonical j w
  bounds : Bounds j
  change : ∀ j' : J G, (∀ x, (j x).val - (j' x).val ∈ D G) → Invariant j j'
  ordinary : ∀ (B : Labels.{u,v} G) [∀ w, Finite (B w)] (F : Rel B), Valid j F → Price j F
  converse : ∀ (B : Labels.{u,v} G) [∀ w, Finite (B w)] (q : ∀ w, Up j w → B w),
    ExactMap j q → Valid j (graphOf j q) ∧ Complete j (graphOf j q) ∧
      Price j (graphOf j q) ∧ 4 * N B = ceiling4 j

def Goal : Prop := ∀ (H : Type u) [AddCommGroup H] [Finite H] (j : J H), Laws.{u,v} j

theorem useOrdinary (result : Goal.{u,v}) (j : J G) (B : Labels.{u,v} G)
    [∀ w, Finite (B w)] (F : Rel B) (a : Valid j F) : Price j F :=
  (result G j).ordinary B F a

theorem useExact (result : Goal.{u,v}) (j : J G) (B : Labels.{u,v} G)
    [∀ w, Finite (B w)] (q : ∀ w, Up j w → B w) (a : ExactMap j q) :
    Valid j (graphOf j q) ∧ Complete j (graphOf j q) ∧
      Price j (graphOf j q) ∧ 4 * N B = ceiling4 j :=
  (result G j).converse B q a

namespace Test
def downJ : J P := asT.comp ((atPoint P (1,0)).smulRight ((0,1) : P))
def flatJ : J P := asT.comp ((atPoint P (1,0)).smulRight ((1,0) : P))
theorem coordinates (x : X P) : (downJ x).val = (0,(rows x).1) ∧
    (flatJ x).val = ((rows x).1,0) ∧ (jI x).val = rows x := by
  change ((rows x).1 * 0, (rows x).1 * 1) = _ ∧
    ((rows x).1 * 1, (rows x).1 * 0) = _ ∧ rows x = rows x
  simp
theorem forms (x y : X P) :
    R downJ x y = (rows x).1 * (rows y).2 ∧
    R flatJ x y = (rows x).1 * (rows y).1 ∧
    R jI x y = (rows x).1 * (rows y).1 + (rows x).2 * (rows y).2 := by
  simp only [evaluate, (coordinates x).1, (coordinates x).2.1, (coordinates x).2.2,
    rowFormula y, zero_mul, add_zero, zero_add, and_self]
theorem downRank : rk (R downJ) = 1 := by
  apply rankOne _ f₁
  · intro e
    have a : R downJ f₁ f₂ = 0 := DFunLike.congr_fun e f₂
    rw [(forms _ _).1] at a
    exact one_ne_zero ((one_mul (1 : k)).symm.trans a)
  · intro x
    rcases (show ∀ a : k, a = 0 ∨ a = 1 by decide) (rows x).1 with t|t
    · left; ext y; rw [(forms _ _).1,t,zero_mul,LinearMap.zero_apply]
    · right; ext y; rw [(forms _ _).1,(forms _ _).1,t]; rfl
theorem flatRank : rk (R flatJ) = 1 := by
  apply rankOne _ f₁
  · intro e
    have a : R flatJ f₁ f₁ = 0 := DFunLike.congr_fun e f₁
    rw [(forms _ _).2.1] at a
    exact one_ne_zero ((one_mul (1 : k)).symm.trans a)
  · intro x
    rcases (show ∀ a : k, a = 0 ∨ a = 1 by decide) (rows x).1 with t|t
    · left; ext y; rw [(forms _ _).2.1,t,zero_mul,LinearMap.zero_apply]
    · right; ext y; rw [(forms _ _).2.1,(forms _ _).2.1,t]; rfl

theorem rankTrap : rk (R downJ) = 1 ∧ rk (R flatJ) = 1 ∧
    ¬ Radical86.Symmetric (R downJ) ∧ Radical86.Symmetric (R flatJ) := by
  refine ⟨downRank, flatRank, ?_, ?_⟩
  · intro e
    have h := e f₁ f₂
    rw [(forms _ _).1,(forms _ _).1] at h
    exact (show (1:k)*1 ≠ 0*0 by decide) h
  · intro x y
    rw [(forms _ _).2.1,(forms _ _).2.1,mul_comm]

theorem nonsingular : Function.Injective (Radical86.A (R downJ)) := by
  intro x y e
  have eq (z : X P) : (rows x).1 * (rows z).2 + (rows z).1 * (rows x).2 =
      (rows y).1 * (rows z).2 + (rows z).1 * (rows y).2 := by
    rw [← (forms _ _).1, ← (forms _ _).1, ← (forms _ _).1, ← (forms _ _).1]
    exact DFunLike.congr_fun e z
  apply rowsBijective.1
  have h₁ := eq f₁
  have h₂ := eq f₂
  rw [show rows f₁ = (1,0) by rfl] at h₁
  rw [show rows f₂ = (0,1) by rfl] at h₂
  exact Prod.ext (by simpa using h₂) (by simpa using h₁)

theorem fourChars : Nat.card (X P) = 4 := by
  rw [Nat.card_congr (Equiv.ofBijective _ rowsBijective),Nat.card_eq_fintype_card]
  decide
theorem planeH : Radical86.h (X P) = 4 := (Radical86.bits (X P)).symm.trans fourChars
theorem each (w : W P) : Nat.card (D₀ downJ w) = 1 := by
  have hn : w.val ∉ Radical86.rad (R downJ) := fun h =>
    w.property (nonsingular ((LinearMap.mem_ker.mp h).trans (map_zero _).symm))
  have e := (Radical86.smallPrice (R downJ) w.val w.property hn).2.2
  rw [planeH] at e
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) e
theorem three : (Radical86.marks (X P)).card = 3 := by
  rw [Radical86.marksCard,planeH]
theorem allThree : Radical86.total (Radical86.kernels (R downJ)) = 3 := by
  unfold Radical86.total Radical86.kernels
  simp_rw [show ∀ w : W P, Nat.card (Radical86.K (R downJ) w.val) = 1 from each]
  rw [Finset.sum_const,three]; rfl
abbrev one (_ : W P) := Unit
def label (w : W P) (_ : Up downJ w) : one w := ()
theorem exactOne : ExactMap downJ (C := one) label := by
  intro w
  refine ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, ?_⟩
  intro x y
  have : Subsingleton (D₀ downJ w) := (Nat.card_eq_one_iff_unique.mp (each w)).1
  have h := Subsingleton.elim (Radical86.projectKernel (R downJ) w.val x)
    (Radical86.projectKernel (R downJ) w.val y)
  exact ⟨fun _ => (Submodule.Quotient.eq _).mp (congrArg Subtype.val h),
    fun _ => Subsingleton.elim _ _⟩
theorem threeLabels : N one = 3 := by
  simp [N, Radical86.total, one, three]

def first : W P := ⟨f₁,fun e => one_ne_zero
  (show (1 : k) = 0 from DFunLike.congr_fun e (1,0))⟩
abbrev kept (w : W P) := PLift (w ≠ first)
def reduced : Rel kept := fun _ _ x => x = 0
theorem validReduced : Valid downJ reduced := by
  refine ⟨fun _ _ => ⟨0,rfl⟩, ?_, ?_⟩
  · intro w c x hx
    rw [show x = 0 from hx]
    exact (Up _ _).zero_mem
  · intro w c b x y hx hy
    rw [show x = 0 from hx,show y = 0 from hy, sub_self]
    exact ⟨fun _ => (spanW w).zero_mem,fun _ => Subsingleton.elim _ _⟩
theorem incomplete : ¬ Complete downJ reduced := by
  intro e
  obtain ⟨c,_⟩ := e first 0 (Submodule.zero_mem _)
  exact c.down rfl
theorem deleted : N kept = 2 ∧ M downJ reduced = 1 := by
  classical
  have a (w : W P) : Nat.card (kept w) = if w = first then 0 else 1 := by
    split
    · rename_i e
      have : IsEmpty (kept w) := ⟨fun c => c.down e⟩
      exact Nat.card_of_isEmpty
    · rename_i e
      exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨⟨e⟩⟩⟩
  have b (w : W P) : Nat.card (Miss downJ reduced w) = if w = first then 1 else 0 := by
    have : Subsingleton (D₀ downJ w) := (Nat.card_eq_one_iff_unique.mp (each w)).1
    split
    · rename_i e
      refine Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨⟨0,?_⟩⟩⟩
      rintro ⟨c,_⟩
      exact c.down e
    · rename_i e
      have : IsEmpty (Miss downJ reduced w) := by
        refine ⟨fun z => z.property ⟨⟨e⟩,0,rfl,?_⟩⟩
        exact congrArg Subtype.val (Subsingleton.elim z.val (0 : D₀ downJ w))
      exact Nat.card_of_isEmpty
  have both : N kept + M downJ reduced = 3 := by
    unfold N M Radical86.total
    rw [← Finset.sum_add_distrib]
    have same (w : W P) : Nat.card (kept w) + Nat.card (Miss downJ reduced w) = 1 := by
      rw [a,b]; split <;> rfl
    simp_rw [same]
    rw [Finset.sum_const,three]; rfl
  have missing : M downJ reduced = 1 := by
    unfold M Radical86.total
    simp_rw [b]
    simp [Radical86.marks]
  exact ⟨by omega,missing⟩

def dup : Rel (G := P) (fun _ => Bool) := fun _ _ x => x = 0
theorem duplicate : (∀ w c, ∃ x, dup w c x) ∧
    (∀ w c x, dup w c x → x ∈ Up downJ w) ∧ ¬ Valid downJ dup := by
  refine ⟨fun _ _ => ⟨0,rfl⟩, ?_, ?_⟩
  · intro w c x hx
    rw [show x = 0 from hx]; exact Submodule.zero_mem _
  · intro v
    exact Bool.false_ne_true ((v.exactPair first false true 0 0 rfl rfl).mpr
      (by rw [sub_self]; exact Submodule.zero_mem _))

theorem inputRanks : rk downJ = 1 ∧ rk flatJ = 1 := by
  constructor
  · apply rankOne _ f₁
    · intro e
      exact (show ((0,1) : P) ≠ 0 by decide)
        ((coordinates f₁).1.symm.trans (congrArg Subtype.val e))
    · intro x
      rcases (show ∀ a : k, a = 0 ∨ a = 1 by decide) (rows x).1 with e|e
      · left; apply Subtype.ext; rw [(coordinates x).1,e]; rfl
      · right; apply Subtype.ext; rw [(coordinates x).1,e,(coordinates f₁).1]; rfl
  · apply rankOne _ f₁
    · intro e
      exact (show ((1,0) : P) ≠ 0 by decide)
        ((coordinates f₁).2.1.symm.trans (congrArg Subtype.val e))
    · intro x
      rcases (show ∀ a : k, a = 0 ∨ a = 1 by decide) (rows x).1 with e|e
      · left; apply Subtype.ext; rw [(coordinates x).2.1,e]; rfl
      · right; apply Subtype.ext; rw [(coordinates x).2.1,e,(coordinates f₁).2.1]; rfl

theorem identitySix : Radical86.Symmetric (R jI) ∧
    Radical86.total (Radical86.kernels (R jI)) = 6 := by
  have sym : Radical86.Symmetric (R jI) := by
    intro x y
    rw [(forms _ _).2.2,(forms _ _).2.2, mul_comm (rows x).1, mul_comm (rows x).2]
  refine ⟨sym,?_⟩
  rw [(Radical86.Applied.identityFamily (R jI)).2.2.mpr sym,planeH]

abbrev idLabels (w : W P) := D₀ jI w
def idMap (w : W P) (x : Up jI w) : idLabels w :=
  Radical86.projectKernel (R jI) w.val x
theorem exactIdentity : ExactMap jI (C := idLabels) idMap := by
  intro w
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨⟨x,(Radical86.evaluate (R jI) w.val x).symm.trans hq⟩,rfl⟩
  · intro x y
    rw [Subtype.ext_iff]
    exact Submodule.Quotient.eq _

theorem emptyMarks : dimX U = 0 ∧ sizeX U = 1 ∧ IsEmpty (W U) ∧
    Radical86.marks (X U) = ∅ ∧ Radical86.total (Radical86.kernels (R (0 : J U))) = 0 ∧
    ceiling4 (0 : J U) = 0 ∧ coarse U = 0 := by
  have hc : sizeX U = 1 := trivialTest.2.2.1
  have hd : dimX U = 0 := Nat.pow_right_injective (by decide : 1 < (2:ℕ))
    ((Radical86.bits (X U)).symm.trans hc)
  have ss := (Nat.card_eq_one_iff_unique.mp trivialTest.2.2.1).1
  have em : IsEmpty (W U) := ⟨fun w => w.property (ss.elim _ _)⟩
  have h₀ : Radical86.marks (X U) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr (fun w _ => em.false w)
  exact ⟨hd,hc,em,h₀, by simp [Radical86.total,h₀],
    by simp [ceiling4,largeN,hc,hd],by simp [coarse,hc]⟩

theorem invisible : h.val = ((2,0) : B) ∧ h ≠ 0 ∧ ev B h = 0 ∧
    line h ≠ 0 ∧ line v ≠ line v + line h ∧ Same (line v) (line v + line h) ∧
    R (line v) = R (line v + line h) ∧ R (line v) ≠ 0 :=
  ⟨rfl,fun e => hiddenDirection.1 (congrArg Subtype.val e),hZero,blindMap.1,distinctVisible⟩

theorem concrete (result : Goal.{0,0}) :
    4 * N kept < ceiling4 downJ ∧ 4 * N one = ceiling4 downJ ∧
    2 * N idLabels = coarse P ∧ Invariant (line v) (line v + line h) := by
  have a := useOrdinary result downJ kept reduced validReduced
  have b := useExact result downJ one label exactOne
  have : ∀ w, Finite (idLabels w) := fun _ => Module.finite_of_finite k
  have c := useExact result jI idLabels idMap exactIdentity
  exact ⟨lt_of_le_of_ne a.sharp (mt a.sharpIff.mp incomplete), b.2.2.2,
    c.2.2.1.uniformIff.mpr ⟨c.2.1,identitySix.1⟩,
    (result B (line v)).change _ distinctVisible.2.1⟩
end Test
end Fibres89
