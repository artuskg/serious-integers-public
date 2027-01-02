import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

namespace Frozen
/- One group, one row per physical occurrence. Each address has two
   orientations. Roots are already limited by the first terminal supply. -/
abbrev Key (k : ℕ) := Fin k × Bool
def flip {k : ℕ} (a : Key k) : Key k := (a.1, !a.2)

def seg (a b n : ℕ) : ℕ := if a ≤ n ∧ n < b then 1 else 0

def tiles (n a : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => seg a (a+d) n + tiles n (a+d) ds

structure Rows (v k : ℕ) where
  name : Fin v → ℕ
  root : Fin v → Bool
  children : Fin v → List ℕ
  degree : Fin v → ℕ
  label : ∀ i, Fin (degree i) → Key k
  source : Key k → ℕ × ℕ
  mark : Key k → ℕ → ℕ

variable {v k : ℕ} (r : Rows v k)

abbrev Dart := Σ i, Fin (r.degree i)
def key (d : Dart r) := r.label d.1 d.2
def span (i : Fin v) (n : ℕ) := seg (r.name i) (r.name i + 1 + (r.children i).sum) n
def roots := ∑ i, if r.root i then 1 else (0 : ℕ)

def Local : Prop :=
  roots r ≤ 1 ∧
  (∀ d : Dart r, r.source (key r d) = (r.name d.1, d.2.val)) ∧
  (∀ i n, (∑ a, r.mark (r.label i a) n) = tiles n (r.name i + 1) (r.children i)) ∧
  (∀ i n, (∑ a, r.mark (flip (r.label i a)) n) = if r.root i then 0 else span r i n)

def Balanced : Prop :=
  ∀ c : Key k, (∑ d : Dart r, if key r d = c then 1 else (0 : ℕ)) =
    ∑ d : Dart r, if flip (key r d) = c then 1 else (0 : ℕ)

def Hyp : Prop := Local r ∧ Balanced r

def Linked (w : Dart r → Dart r) : Prop :=
  Function.Involutive w ∧ ∀ d, w d ≠ d ∧ key r (w d) = flip (key r d)

def Cover : Prop :=
  ∀ n, (∑ i, if n = r.name i then 1 else (0 : ℕ)) =
      (∑ i, if r.root i then span r i n else 0) ∧
    (∑ i, if n = r.name i then 1 else (0 : ℕ)) ≤ roots r

def Statement : Prop :=
  ∀ (v k : ℕ) (r : Rows v k), Hyp r →
    Cover r ∧ Function.Injective r.name ∧ (roots r = 0 → v = 0) ∧ ∃! w, Linked r w

abbrev Posted (v k : ℕ) (ok : Rows v k → Prop) := { r : Rows v k // Hyp r ∧ ok r }
abbrev Wired (v k : ℕ) (ok : Rows v k → Prop) :=
  Σ x : { r : Rows v k // Hyp r ∧ ok r ∧ Function.Injective r.name },
    { w // Linked x.val w }

def Consumer : Prop :=
  ∀ (v k : ℕ) (ok : Rows v k → Prop), ∃ e : Wired v k ok ≃ Posted v k ok,
    ∀ x, (e x).val = x.1.val

theorem adapter : Statement → Consumer := by
  intro h n m ok
  let f : Wired n m ok → Posted n m ok := fun x =>
    ⟨x.1.val, x.1.property.1, x.1.property.2.1⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a,ha,_,_⟩,w⟩ ⟨⟨b,_,_,_⟩,z⟩ eq
      have hab : a = b := congrArg Subtype.val eq
      subst b
      have hw : w = z := Subtype.ext ((h n m a ha).2.2.2.unique w.property z.property)
      subst z
      rfl
    · rintro ⟨a,ha,g⟩
      obtain ⟨_,inj,_,w,hw,_⟩ := h n m a ha
      exact ⟨⟨⟨a,ha,g,inj⟩,⟨w,hw⟩⟩,rfl⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

/- The first edge joins the two rows. The second slot of the root
   also has an outgoing edge, parallel to the first, with zero mark. -/
abbrev good : Rows 2 2 where
  name := fun i => i.val+1
  root := fun i => decide (i = 0)
  children := fun i => if i = 0 then [1] else []
  degree := fun _ => 2
  label := fun i p => (p, decide (i = 1))
  source := fun c => (if c.2 then 2 else 1, c.1.val)
  mark := fun c n => if c = (0,false) then seg 2 3 n else 0

def NontrivialCase (a : Rows 2 2) : Prop :=
  a.degree 0 = 2 ∧ a.degree 1 = 2 ∧ roots a = 1 ∧
    a.children 0 = [1] ∧ ∃ d e : Dart a, d.1 ≠ e.1 ∧ key a d = flip (key a e)

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  refine ⟨?_,⟨by decide,by decide,?_,?_⟩,by unfold Balanced; decide⟩
  · unfold NontrivialCase
    decide
  · intro i n
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [good, tiles]
  · intro i n
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [good, span, flip]

example : NontrivialCase good ∧ Hyp good := satisfier

/- The root reports a child, but its reciprocal unit is absent. -/
abbrev bad : Rows 1 1 where
  name := fun _ => 1
  root := fun _ => true
  children := fun _ => [1]
  degree := fun _ => 1
  label := fun _ p => (p,false)
  source := fun c => (if c.2 then 2 else 1, c.1.val)
  mark := fun c n => if c.2 then 0 else seg 2 3 n

theorem excluded : ¬ Hyp bad := by
  intro h
  have e := h.2 (0,false)
  revert e
  decide

example : ¬ Hyp bad := excluded

abbrev edge : Rows 1 1 where
  name := fun _ => 1
  root := fun _ => true
  children := fun _ => []
  degree := fun _ => 2
  label := fun _ p => (0,decide (p.val = 1))
  source := fun c => (1, if c.2 then 1 else 0)
  mark := fun _ _ => 0

theorem boundary : Hyp edge ∧ Local bad := by
  refine ⟨⟨⟨by decide,by decide,?_,?_⟩,by unfold Balanced; decide⟩,by
    refine ⟨by decide,by decide,?_,?_⟩
    · intros; simp [bad, tiles]
    · intros; simp [bad, flip]⟩
  · intros; simp [edge, tiles]
  · intros; simp [edge]

example : Hyp edge := boundary.1
end Frozen
