import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation

namespace Frozen

/- One tag includes the descriptor and the chosen index.
   Slots carry independent numerical state alphabets.
   The cover equations are local in one tag. They say nothing
   about which tags are active, or how often. -/

structure Book (n r t : ℕ) where
  size : Fin n → ℕ
  anchor : (d : Fin n) → Fin (size d)
  link : (d : Fin n) → Fin (size d) → Fin (size d) → Prop
  reach : ∀ d p, Relation.ReflTransGen (link d) (anchor d) p
  hit : Fin n → Fin r → ℕ
  live : ∀ d, ∃ x, 1 ≤ hit d x
  roots : Fin n → ℕ
  top : Fin n → Fin r → ℕ
  small : ∀ d x, top d x ≤ roots d
  flux : Fin n → Fin t → ℤ
  mark : Fin t → Fin r → ℤ
  pieces : ∀ d x, (hit d x : ℤ) =
    (top d x : ℤ) + ∑ a, flux d a * mark a x

variable {n r t : ℕ}

abbrev States (B : Book n r t) := (d : Fin n) → Fin (B.size d) → Type

abbrev Records (B : Book n r t) (S : States B) :=
  (d : Fin n) → (p : Fin (B.size d)) → Multiset (S d p)

abbrev Picks (B : Book n r t) (S : States B) :=
  (d : Fin n) → Option ((p : Fin (B.size d)) → S d p)

def pack (B : Book n r t) {S : States B} (c : Picks B S) : Records B S :=
  fun d p => match c d with
    | none => 0
    | some f => {f p}

def count (B : Book n r t) {S : States B} (y : Records B S) (d : Fin n) : ℕ :=
  (y d (B.anchor d)).card

def Accept (B : Book n r t) {S : States B} (y : Records B S) : Prop :=
  (∀ d p q, B.link d p q → (y d p).card = (y d q).card) ∧
  (∑ d, count B y d * B.roots d) = 1 ∧
  ∀ a, (∑ d, (count B y d : ℤ) * B.flux d a) = 0

def Cover (B : Book n r t) {S : States B} (y : Records B S) : Prop :=
  ∀ x, (∑ d, count B y d * B.hit d x) = (∑ d, count B y d * B.top d x) ∧
    (∑ d, count B y d * B.hit d x) ≤ 1

def Statement : Prop :=
  ∀ (n r t : ℕ) (B : Book n r t) (S : States B) (y : Records B S),
    Accept B y → Cover B y ∧ ∃! c : Picks B S, pack B c = y

abbrev Expanded (B : Book n r t) (S : States B) (ok : Records B S → Prop) :=
  { c : Picks B S // Accept B (pack B c) ∧ ok (pack B c) ∧ Cover B (pack B c) }

abbrev NewAccepted (B : Book n r t) (S : States B) (ok : Records B S → Prop) :=
  { y : Records B S // Accept B y ∧ ok y }

def Consumer : Prop :=
  ∀ (n r t : ℕ) (B : Book n r t) (S : States B) (ok : Records B S → Prop),
    ∃ e : Expanded B S ok ≃ NewAccepted B S ok,
      (∀ c, (e c).val = pack B c.val) ∧
      ∀ [Fintype (Expanded B S ok)] [Fintype (NewAccepted B S ok)]
        (w : Records B S → ℝ),
        (∑ c : Expanded B S ok, w (pack B c.val)) =
          ∑ y : NewAccepted B S ok, w y.val

theorem adapter : Statement → Consumer := by
  intro h n r t B S ok
  let f : Expanded B S ok → NewAccepted B S ok :=
    fun c => ⟨pack B c.val, c.property.1, c.property.2.1⟩
  have hf : Function.Bijective f := by
    constructor
    · intro c c' he
      apply Subtype.ext
      apply (h n r t B S (f c).val (f c).property.1).2.unique
      · rfl
      · exact (congrArg Subtype.val he).symm
    · intro y
      obtain ⟨cov, c, hc, _⟩ := h n r t B S y.val y.property.1
      refine ⟨⟨c, ?_⟩, ?_⟩
      · rw [hc]
        exact ⟨y.property.1, y.property.2, cov⟩
      · exact Subtype.ext hc
  let e := Equiv.ofBijective f hf
  refine ⟨e, fun _ => rfl, ?_⟩
  intro _ _ w
  exact e.sum_comp (fun y => w y.val)

example (h : Statement) : Consumer := adapter h

/- Two descriptors, old names 0 and 1. The first owns the root and
   issues a child interval containing just 1. The second consumes it.
   Both replacements have two positions, possibly with equal states. -/
def testBook : Book 2 2 1 where
  size := fun _ => 2
  anchor := fun _ => 0
  link := fun _ _ _ => True
  reach := fun _ _ => Relation.ReflTransGen.single trivial
  hit := fun d x => if d = x then 1 else 0
  live := by decide
  roots := fun d => if d = 0 then 1 else 0
  top := fun d _ => if d = 0 then 1 else 0
  small := fun _ _ => le_rfl
  flux := fun d _ => if d = 0 then -1 else 1
  mark := fun _ x => if x = 1 then 1 else 0
  pieces := by decide

abbrev Bits : States testBook := fun _ _ => Bool
abbrev Probe := Records testBook Bits

def Hyp (y : Probe) := Accept testBook y
def NontrivialCase (y : Probe) : Prop := y 0 (0 : Fin 2) = {true} ∧ y 0 (1 : Fin 2) = {false} ∧ y 1 (0 : Fin 2) = {true}

def good : Probe := fun _ p => {decide (p.val = 0)}
def bad : Probe := fun d _ => if d = 0 then {true} else {true, false}
def edge : Probe := fun _ _ => {false}

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  refine ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ => rfl, ?_, ?_⟩
  · decide
  · decide

example : NontrivialCase good ∧ Hyp good := satisfier

theorem excluded : ¬ Hyp bad := by
  intro hb
  have h := hb.2.2 0
  have hn : (∑ d, (count testBook bad d : ℤ) * testBook.flux d 0) ≠ 0 := by decide
  exact hn h

example : ¬ Hyp bad := excluded

theorem boundary : Hyp edge ∧ Cover testBook edge := by
  refine ⟨⟨fun _ _ _ _ => rfl, ?_, ?_⟩, ?_⟩
  · decide
  · decide
  · unfold Cover
    decide

example : Hyp edge := boundary.1

end Frozen
