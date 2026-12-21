import Mathlib

noncomputable section
open Module
universe u v
namespace Radical86
abbrev k := ZMod 2
abbrev Form (V : Type u) [AddCommGroup V] [Module k V] := V →ₗ[k] V →ₗ[k] k
abbrev Mark (V : Type u) [Zero V] := {w : V // w ≠ 0}
variable {V : Type u} [AddCommGroup V] [Module k V]

def A (R : Form V) : Form V := R + R.flip
def rad (R : Form V) := LinearMap.ker (A R)
def s (R : Form V) := finrank k (LinearMap.range (A R))
def Symmetric (R : Form V) : Prop := ∀ x y, R x y = R y x
def line (w : V) := k ∙ w
abbrev Q (w : V) := V ⧸ line w
def col (R : Form V) (w : V) := (A R).flip w
def upstairs (R : Form V) (w : V) := LinearMap.ker (col R w)
def inside (R : Form V) (w : V) := (line w).comap (upstairs R w).subtype

-- Subtraction makes the lift well-typed by cancellation alone. The contract
-- separately requires its agreement with the prescribed sum on every class.
def down (R : Form V) (w : V) : Q w →ₗ[k] k :=
  (line w).liftQ (R.flip w - R w) (by
    rw [line, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact sub_self (R w w))
def K (R : Form V) (w : V) := LinearMap.ker (down R w)
def Large (R : Form V) := {w : Mark V // w.val ∈ rad R}
def L (R : Form V) := Nat.card (Large R)

variable (V) in
def d := finrank k V
variable (V) in
def h := 2 ^ d V
variable (V) in
def marks [FiniteDimensional k V] : Finset (Mark V) := by
  letI : Finite V := Module.finite_of_finite k
  letI := Fintype.ofFinite (Mark V)
  exact Finset.univ
def total [FiniteDimensional k V] (C : Mark V → Type v) : ℕ :=
  ∑ w ∈ marks V, Nat.card (C w)
def kernels (R : Form V) (w : Mark V) := ↥(K R w.val)

structure Laws [FiniteDimensional k V] (R : Form V) : Prop where
  symmetric : Symmetric (A R)
  alternating : ∀ x, A R x x = 0
  evenRank : Even (s R)
  rankNull : s R + finrank k (rad R) = d V
  leDim : s R ≤ d V
  eval : ∀ w x, down R w (Submodule.Quotient.mk x) = A R x w
  inclusion : ∀ w, line w ≤ upstairs R w
  comparison : ∀ w, ∃ e : (upstairs R w ⧸ inside R w) ≃ₗ[k] K R w,
    ∀ x : upstairs R w, (e (Submodule.Quotient.mk x)).val = Submodule.Quotient.mk x.val
  criterion : ∀ w, w ∈ rad R ↔ ∀ x, R x w = R w x
  vanishes : ∀ w, w ∈ rad R ↔ down R w = 0
  lineSize : ∀ w : V, w ≠ 0 → Nat.card (line w) = 2
  large : ∀ w : V, w ≠ 0 → w ∈ rad R →
    finrank k (K R w) + 1 = d V ∧ 2 * Nat.card (K R w) = h V
  small : ∀ w : V, w ≠ 0 → w ∉ rad R → 2 ≤ d V ∧
    finrank k (K R w) + 2 = d V ∧ 4 * Nat.card (K R w) = h V
  count : L R = 2 ^ (d V - s R) - 1
  odd : Odd (d V) → 0 < L R
  allLarge : (∀ w : Mark V, w.val ∈ rad R) ↔ Symmetric R
  summed : ∀ (C : Mark V → Type v) [∀ w, AddCommGroup (C w)] [∀ w, Module k (C w)],
    (∀ w, C w ≃ₗ[k] K R w.val) →
    4 * total C = h V * ((h V - 1) + L R) ∧
    total C ≤ h V * (h V - 1) / 2 ∧
    (total C = h V * (h V - 1) / 2 ↔ Symmetric R)

def Contract : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W] (R : Form W),
    Laws.{u,v} R

namespace Controls
abbrev P := k × k
abbrev T := k × k × k
abbrev Z := Fin 0 → k
def cross : Form P :=
  (LinearMap.mul k k).compl₁₂ (LinearMap.fst k k k) (LinearMap.snd k k k)
def dot : Form P :=
  (LinearMap.mul k k).compl₁₂ (LinearMap.fst k k k) (LinearMap.fst k k k) +
  (LinearMap.mul k k).compl₁₂ (LinearMap.snd k k k) (LinearMap.snd k k k)
def extCross : Form T :=
  (LinearMap.mul k k).compl₁₂ (LinearMap.fst k k P)
    ((LinearMap.fst k k k).comp (LinearMap.snd k k P))
def last : T := (0, 0, 1)
def lastMark : Mark T := ⟨last, by decide⟩

-- A concrete list of representatives must cover the actual kernel exactly once.
theorem chart {I : Type} (R : Form V) (w : V) (f : I → V)
    (ok : ∀ i, R (f i) w - R w (f i) = 0)
    (sep : ∀ i j, (∃ c : k, c • w = f i - f j) → i = j)
    (cover : ∀ x, R x w - R w x = 0 → ∃ i, ∃ c : k, c • w = f i - x) :
    Nat.card (K R w) = Nat.card I := by
  let g : I → K R w := fun i => ⟨Submodule.Quotient.mk (f i), ok i⟩
  have inj : Function.Injective g := by
    intro i j hij
    have he : (Submodule.Quotient.mk (f i) : Q w) = Submodule.Quotient.mk (f j) :=
      congrArg Subtype.val hij
    exact sep i j (Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq _).mp he))
  have surj : Function.Surjective g := by
    rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨i, hi⟩ := cover x hq
    exact ⟨i, Subtype.ext ((Submodule.Quotient.eq _).mpr
      (Submodule.mem_span_singleton.mpr hi))⟩
  exact (Nat.card_congr (Equiv.ofBijective g ⟨inj,surj⟩)).symm

theorem full [FiniteDimensional k V] [Fintype (Mark V)] :
    marks V = Finset.univ := by
  ext w
  simp [marks]

theorem zeroDim (C : Mark Z → Type v) :
    d Z = 0 ∧ h Z = 1 ∧ marks Z = ∅ ∧ total C = 0 := by
  have m : marks Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun w _ => w.property (Subsingleton.elim _ _))
  simp [d, h, m, total]

theorem oneDim : d k = 1 ∧ (1 : k) ≠ 0 ∧ Nat.card (Q (1 : k)) = 1 ∧
    Nat.card (K (LinearMap.mul k k) 1) = 1 := by
  have q : Nat.card (Q (1 : k)) = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨0, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_span_singleton.mpr ⟨x, mul_one _⟩)
  have : Subsingleton (Q (1 : k)) := (Nat.card_eq_one_iff_unique.mp q).1
  exact ⟨by simp [d], one_ne_zero, q, Nat.card_eq_one_iff_unique.mpr
    ⟨inferInstance, ⟨0⟩⟩⟩

theorem zeroExcluded : Nat.card (line (0 : k)) = 1 ∧ Nat.card (line (0 : k)) ≠ 2 := by
  simp [line]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem planeEach (w : Mark P) : Nat.card (K cross w.val) = 1 := by
  have cert : ∀ z : P, z ≠ 0 → ∀ x : P,
      cross x z - cross z x = 0 → ∃ _i : Unit, ∃ c : k, c • z = (0 : P) - x := by
    decide +kernel
  rw [chart cross w.val (fun _ : Unit => 0) (by simp)
    (fun _ _ _ => Subsingleton.elim _ _) (cert w.val w.property)]
  simp

def transverse (z : P) (t : k) : P := if z = (1,0) then (0,t) else (t,0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem dotEach (w : Mark P) : Nat.card (K dot w.val) = 2 := by
  have cert : ∀ z : P, z ≠ 0 →
      (∀ i, dot (transverse z i) z - dot z (transverse z i) = 0) ∧
      (∀ i j, (∃ c : k, c • z = transverse z i - transverse z j) → i = j) ∧
      (∀ x, dot x z - dot z x = 0 → ∃ i, ∃ c : k, c • z = transverse z i - x) := by
    decide +kernel
  obtain ⟨a,b,c⟩ := cert w.val w.property
  rw [chart dot w.val (transverse w.val) a b c]
  exact Nat.card_eq_fintype_card.trans (ZMod.card 2)

theorem planeSum : total (kernels cross) = 3 := by
  unfold total kernels
  simp_rw [planeEach]
  rw [full, Finset.sum_const, Finset.card_univ]
  decide +kernel

theorem dotSum : total (kernels dot) = 6 := by
  unfold total kernels
  simp_rw [dotEach]
  rw [full, Finset.sum_const, Finset.card_univ]
  decide +kernel

theorem distinctFails :
    (marks P).image (fun w => Nat.card (K cross w.val)) = {1} ∧
    ((marks P).image (fun w => Nat.card (K cross w.val))).card ≠ total (kernels cross) := by
  have non : (marks P).Nonempty := ⟨⟨(1,0), by decide⟩, by rw [full]; simp⟩
  simp_rw [planeEach]
  simp [Finset.image_const non, planeSum]

theorem rawFails :
    let w : P := (1,1)
    w ≠ 0 ∧ (Submodule.Quotient.mk w : Q w) = Submodule.Quotient.mk 0 ∧
    cross w w ≠ cross 0 w ∧ ¬ ∃ g : Q w → k, ∀ x, g (Submodule.Quotient.mk x) = cross x w := by
  intro w
  have he : (Submodule.Quotient.mk w : Q w) = Submodule.Quotient.mk 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self w)
  have hn : cross w w ≠ cross 0 w := by unfold w; decide +kernel
  refine ⟨by unfold w; decide +kernel, he, hn, ?_⟩
  rintro ⟨g, hg⟩
  exact hn ((hg w).symm.trans ((congrArg g he).trans (hg 0)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem cubeRad (w : Mark T) : w.val ∈ rad extCross ↔ w = lastMark := by
  have cert : ∀ z : T, z ≠ 0 → ((∀ x, extCross z x + extCross x z = 0) ↔ z = last) := by
    decide +kernel
  rw [rad, LinearMap.mem_ker, LinearMap.ext_iff, Subtype.ext_iff]
  exact cert w.val w.property

def axis (t : k) : T := (0,0,t)
def slice (t : P) : T := (t.1,t.2,0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem cubeEach (w : Mark T) :
    Nat.card (K extCross w.val) = if w = lastMark then 4 else 2 := by
  by_cases hw : w = lastMark
  · subst w
    simp only [↓reduceIte]
    change Nat.card (K extCross last) = 4
    rw [chart extCross last slice (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  · have cert : ∀ z : T, z ≠ 0 → z ≠ last →
        (∀ i, extCross (axis i) z - extCross z (axis i) = 0) ∧
        (∀ i j, (∃ c : k, c • z = axis i - axis j) → i = j) ∧
        (∀ x, extCross x z - extCross z x = 0 → ∃ i, ∃ c : k, c • z = axis i - x) := by
      decide +kernel
    obtain ⟨a,b,c⟩ := cert w.val w.property (fun e => hw (Subtype.ext e))
    simp only [hw, ↓reduceIte]
    rw [chart extCross w.val axis a b c]
    exact Nat.card_eq_fintype_card.trans (ZMod.card 2)

set_option maxRecDepth 4096 in
theorem cubeSum : total (kernels extCross) = 16 := by
  unfold total kernels
  simp_rw [cubeEach]
  rw [full]
  decide +kernel

theorem planeLarge : L cross = 0 := by
  have cert : ∀ z : P, z ≠ 0 → ¬ ∀ x, cross z x + cross x z = 0 := by decide +kernel
  have : IsEmpty (Large cross) := ⟨fun w =>
    cert w.val.val w.val.property (LinearMap.ext_iff.mp (LinearMap.mem_ker.mp w.property))⟩
  exact Nat.card_of_isEmpty

theorem modelDimensions : d P = 2 ∧ d T = 3 ∧ Symmetric dot ∧ ¬ Symmetric cross := by
  refine ⟨by norm_num [d, Module.finrank_prod], by norm_num [d, Module.finrank_prod],
    ?_, ?_⟩ <;> unfold Symmetric <;> decide +kernel

theorem supplied (result : Contract.{0,v}) (C : Mark P → Type v)
    [∀ w, AddCommGroup (C w)] [∀ w, Module k (C w)]
    (e : ∀ w, C w ≃ₗ[k] K cross w.val) : total C = 3 := by
  have t := ((result P cross).summed C e).1
  have hp : h P = 4 := by norm_num [h, d, Module.finrank_prod]
  rw [hp, planeLarge] at t
  omega
end Controls
end Radical86
