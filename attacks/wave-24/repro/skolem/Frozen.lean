import Mathlib
import SkolemPositivity
import Persistence

namespace Frozen

open Row31 Row31.Ladder

def Statement : Prop :=
  ∃ B : Datum → ℕ, Computable B ∧
    ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false

def Consumer : Prop := SkolemPositivity.Statement

noncomputable def good : Datum := Moving.datum 1
def bad : Datum := (([1],[]),0)
def Hyp (d : Datum) : Prop := live d = true
def NontrivialCase (d : Datum) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m < regularCut d ∧ ∀ k, test d (k,m) = true

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  obtain ⟨hl,ht,hc⟩ := Moving.witness 1
  exact ⟨⟨1,Nat.zero_lt_one,hc,fun k => (ht k 1).mpr rfl⟩,hl⟩

theorem excluded : ¬ Hyp bad := by
  have hv : Phase.valid bad = false := by decide
  simp [Hyp,live,hv]

theorem boundary : test good (1,1) = true ∧
    (∀ m : ℕ, 1 < m → test good (1,m) = false) ∧
    test good (0,1) = true := by
  have h := (Moving.witness 1).2.1
  exact ⟨(h 1 1).mpr rfl,fun m hm =>
    Bool.eq_false_iff.mpr (mt (h 1 m).mp hm.ne'),(h 0 1).mpr rfl⟩

example : NontrivialCase good ∧ Hyp good := satisfier
example : ¬ Hyp bad := excluded
example : test good (1,1) = true ∧
    (∀ m : ℕ, 1 < m → test good (1,m) = false) ∧
    test good (0,1) = true := boundary

theorem directTail (h : Row31.PersistentLast) : Row31.RelativeTail := by
  obtain ⟨B,hb,hand⟩ := h
  let G := fun d => max (B d) (max (scale d) (price d))
  have cg : Computable G := Primrec.nat_max.to_comp.comp hb
    (Primrec.nat_max.to_comp.comp scale_comp price_computable)
  let cost := fun d : Datum => max (G d + 1) (tailPrice d.1.1.length (price d,G d))
  have cc : Computable cost := Primrec.nat_max.to_comp.comp (Computable.succ.comp cg)
    (price_comp.comp (Computable.list_length.comp (Computable.fst.comp Computable.fst))
      (price_computable.pair cg))
  let g := fun (_ : ℕ) (d : Datum) => cost d
  let zero : Cutoff := fun _ _ => 0
  refine ⟨aggregate g zero,aggregate_comp (g := g) (F := zero)
    (cc.comp Computable.snd) (Computable.const 0),?_⟩
  intro k H a u hu r hr s β Q hQ hn m hm
  let d := dataOf a u r
  have hd : Presented d β Q := ⟨k,H,a,u,r,hu,hr,rfl,hQ,hn⟩
  have hc : cost d ≤ m := (aggregate_spec g zero hu hr).trans hm
  have hg : G d < m := (le_max_left _ _).trans hc
  have hp : tailPrice k (price d,G d) ≤ m := by
    have ht : tailPrice d.1.1.length (price d,G d) ≤ m := (le_max_right _ _).trans hc
    simpa only [d,dataOf,List.length_ofFn] using ht
  have hscale : scale d ≤ G d := (le_max_left _ _).trans (le_max_right _ _)
  have hprice : price d ≤ G d := (le_max_right _ _).trans (le_max_right _ _)
  have hB : B d ≤ G d := le_max_left _ _
  obtain ⟨w,hw,hcover⟩ := narrow_gap hd hscale
  apply (subdominant_bound hu hr hQ hw hp).trans_le
  by_contra! he
  have hit := hcover m (hprice.trans_lt hg) he.le
  have ht := (test_iff d (G d) m).mpr hit.2
  exact Bool.false_ne_true ((hand d hit.1.1.live m (hB.trans_lt hg)).symm.trans (test_mono hB ht))

theorem direct (h : Row31.PersistentLast) : SkolemPositivity.Statement := by
  have tail := directTail h
  exact reduce31 listFactsW10 forms_proved tail
    (phases_of_bounded (bounded_of_tests (clause03 tail) phaseTests_proved))

theorem adapter : Statement → Consumer := direct

end Frozen
