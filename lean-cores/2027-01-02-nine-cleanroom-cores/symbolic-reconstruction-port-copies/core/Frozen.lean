import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation

namespace Fibre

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

end Fibre

namespace Frozen
open Fibre

variable {n r t : ℕ}

-- A source key consists of an old name and an arbitrary port label.
-- The port label can distinguish internal and exterior ports.
structure Layout (B : Book n r t) where
  num : Fin n → ℕ
  pos : (d : Fin n) → Fin (num d) → Fin (B.size d)
  src : (d : Fin n) → Fin (num d) → Fin r × ℕ
  dst : (d : Fin n) → Fin (num d) → Fin r × ℕ
  owned : ∀ d a, 1 ≤ B.hit d (src d a).1
  separate : ∀ d, Function.Injective (src d)

variable {B : Book n r t} {S : States B}

-- Each physical occurrence at a position really has every prescribed port.
structure Dart (L : Layout B) (y : Records B S) where
  tag : Fin n
  port : Fin (L.num tag)
  copyNo : Fin (y tag (L.pos tag port)).card

def origin {L : Layout B} {y : Records B S} (a : Dart L y) :=
  L.src a.tag a.port

def demand {L : Layout B} {y : Records B S} (a : Dart L y) :=
  L.dst a.tag a.port

abbrev Test (L : Layout B) (S : States B) :=
  (y : Records B S) → Dart L y → Dart L y → Prop

def Pair {L : Layout B} (T : Test L S) (y : Records B S) (a b : Dart L y) : Prop :=
  a ≠ b ∧ demand a = origin b ∧ demand b = origin a ∧ T y a b ∧ T y b a

def Local {L : Layout B} (T : Test L S) (y : Records B S) : Prop :=
  ∀ a, ∃ b, Pair T y a b

def Linked {L : Layout B} (T : Test L S) (y : Records B S)
    (w : Dart L y → Dart L y) : Prop :=
  Function.Involutive w ∧ ∀ a, Pair T y a (w a)

def Statement : Prop :=
  Fibre.Statement ∧
  ∀ (n r t : ℕ) (B : Book n r t) (S : States B) (L : Layout B)
    (T : Test L S) (y : Records B S), Accept B y →
      Function.Injective (origin (L := L) (y := y)) ∧
      (Local T y → ∃! w, Linked T y w)

abbrev Indexed (L : Layout B) (T : Test L S) (ok : Records B S → Prop) :=
  Expanded B S (fun y => ok y ∧ Local T y)

abbrev Physical (L : Layout B) (T : Test L S) (ok : Records B S → Prop) :=
  (y : NewAccepted B S ok) × { w // Linked T y.val w }

def Consumer : Prop :=
  ∀ (n r t : ℕ) (B : Book n r t) (S : States B) (L : Layout B)
    (T : Test L S) (ok : Records B S → Prop),
    ∃ e : Indexed L T ok ≃ Physical L T ok,
      (∀ c, (e c).1.val = pack B c.val) ∧
      ∀ [Fintype (Indexed L T ok)] [Fintype (Physical L T ok)]
        (w : Records B S → ℝ),
        (∑ c : Indexed L T ok, w (pack B c.val)) =
          ∑ u : Physical L T ok, w u.1.val

theorem adapter : Statement → Consumer := by
  intro h n r t B S L T ok
  let Valid := NewAccepted B S (fun y => ok y ∧ Local T y)
  obtain ⟨f, hf, _⟩ := Fibre.adapter h.1 n r t B S (fun y => ok y ∧ Local T y)
  let forget : Physical L T ok → Valid := fun u =>
    ⟨u.1.val, u.1.property.1, u.1.property.2, fun a => ⟨u.2.val a, u.2.property.2 a⟩⟩
  have bij : Function.Bijective forget := by
    constructor
    · rintro ⟨y, w⟩ ⟨z, v⟩ he
      have yz : y = z := Subtype.ext (congrArg (fun u : Valid => u.val) he)
      subst z
      have aux : Local T y.val := fun a => ⟨w.val a, w.property.2 a⟩
      have unique := (h.2 n r t B S L T y.val y.property.1).2 aux
      have wv : w = v := Subtype.ext (unique.unique w.property v.property)
      cases wv
      rfl
    · intro u
      obtain ⟨w, hw, _⟩ := (h.2 n r t B S L T u.val u.property.1).2 u.property.2.2
      exact ⟨⟨⟨u.val, u.property.1, u.property.2.1⟩, w, hw⟩, Subtype.ext rfl⟩
  let g := Equiv.ofBijective forget bij
  let e := f.trans g.symm
  have law (c : Indexed L T ok) : (e c).1.val = pack B c.val := by
    have he : g (e c) = f c := g.apply_symm_apply (f c)
    exact (congrArg Subtype.val he).trans (hf c)
  refine ⟨e, law, ?_⟩
  intro _ _ w
  calc
    _ = ∑ c : Indexed L T ok, w (e c).1.val := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [law]
    _ = _ := e.sum_comp (fun u => w u.1.val)

example (h : Statement) : Consumer := adapter h

-- Two ports per tag. Under the good layout they make two parallel edges.
-- The bad layout demands a nonexistent third port. The boundary layout
-- pairs distinct ports of a single position, giving a loop at each tag.
structure Probe where
  other : Bool
  absent : Bool

def layout (q : Probe) : Layout testBook where
  num := fun _ => 2
  pos := fun _ _ => (0 : Fin 2)
  src := fun d a => (d, a.val)
  dst := fun d a =>
    (if q.other then (if d = 0 then 1 else 0) else d,
     if q.absent then 2 else if q.other then a.val else 1 - a.val)
  owned := by intro d a; simp [testBook]
  separate := by
    intro d a b h
    exact Fin.ext (congrArg Prod.snd h)

def tap (q : Probe) : Test (layout q) Bits := fun _ _ _ => True
def Hyp (q : Probe) : Prop := Accept testBook Fibre.good ∧ Local (tap q) Fibre.good
def NontrivialCase (q : Probe) : Prop := q.other = true ∧ q.absent = false
def good : Probe := ⟨true, false⟩
def bad : Probe := ⟨true, true⟩
def edge : Probe := ⟨false, false⟩

def dart (q : Probe) (i j : Fin 2) : Dart (layout q) Fibre.good :=
  ⟨i, j, ⟨0, Nat.zero_lt_succ 0⟩⟩

theorem four (q : Probe) (a : Dart (layout q) Fibre.good) : ∃ i j, a = dart q i j := by
  rcases a with ⟨i, j, k⟩
  refine ⟨i, j, ?_⟩
  have hk : k = (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  cases hk
  rfl

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  refine ⟨⟨rfl, rfl⟩, Fibre.satisfier.2, ?_⟩
  have pairs : ∀ i j : Fin 2, Pair (tap good) Fibre.good (dart good i j)
      (dart good (if i = 0 then 1 else 0) j) := by
    intro i j
    have ne : ∀ k : Fin 2, k ≠ (if k = 0 then 1 else 0) := by decide
    refine ⟨fun h => ne i (congrArg Dart.tag h), rfl, ?_, trivial, trivial⟩
    have inv : ∀ k : Fin 2, (if (if k = 0 then (1 : Fin 2) else 0) = 0 then 1 else 0) = k := by decide
    exact Prod.ext (inv i) rfl
  intro a
  obtain ⟨i, j, rfl⟩ := four good a
  exact ⟨_, pairs i j⟩

example : NontrivialCase good ∧ Hyp good := satisfier

theorem excluded : ¬ Hyp bad := by
  intro h
  obtain ⟨b, _, he, _⟩ := h.2 (dart bad 0 0)
  have eq : 2 = b.port.val := congrArg Prod.snd he
  have lt : b.port.val < 2 := b.port.isLt
  exact (Nat.ne_of_lt lt) eq.symm

example : ¬ Hyp bad := excluded

theorem boundary : Hyp edge := by
  refine ⟨Fibre.satisfier.2, ?_⟩
  intro a
  obtain ⟨i, j, rfl⟩ := four edge a
  let j' : Fin 2 := if j = 0 then 1 else 0
  have no : ∀ k : Fin 2, k.val ≠ (if k = 0 then (1 : Fin 2) else 0).val := by decide
  have fwd : ∀ k : Fin 2, 1 - k.val = (if k = 0 then (1 : Fin 2) else 0).val := by decide
  have rev : ∀ k : Fin 2, 1 - (if k = 0 then (1 : Fin 2) else 0).val = k.val := by decide
  refine ⟨dart edge i j', ?_, Prod.ext rfl (fwd j), Prod.ext rfl (rev j), trivial, trivial⟩
  intro he
  exact no j (congrArg (fun a => (origin a).2) he)

example : Hyp edge := boundary

end Frozen
