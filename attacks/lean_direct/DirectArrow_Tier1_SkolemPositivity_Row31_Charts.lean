import row31_charts.Comparison
import row31_charts.Controls
import row31_charts.Moving

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

/-! Exact residual for the unmodified Row 31 chart interface.
The point construction proves the reverse reduction given a bound.
No bound for all persistent inputs is asserted here. -/

namespace Row31

open Ladder

/-- Only the persistent branch of the computable test needs a new bound. -/
def PersistentLast : Prop :=
  ∃ B : Datum → ℕ, Computable B ∧
    ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false

/-- One may work only beyond the computable cutoff for all real
coefficient-polynomial zeros. Increasing the bound shrinks the test. -/
theorem persistentLast_of_regular (B : Datum → ℕ) (hb : Computable B)
    (h : ∀ d, live d = true → ∀ m, B d < m → regularCut d ≤ m → test d (B d,m) = false) :
    PersistentLast := by
  refine ⟨fun d => max (B d) (regularCut d),Primrec.nat_max.to_comp.comp hb regularCut_comp,?_⟩
  intro d hl m hm
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm
  exact Bool.eq_false_iff.mpr fun ht => Bool.false_ne_true
    ((h d hl m h₁ h₂.le).symm.trans (test_mono (le_max_left _ _) ht))

theorem arithmeticCharts_iff_last : ArithmeticCharts ↔ Last := charts_iff_last

theorem arithmeticCharts_iff_persistent : ArithmeticCharts ↔ PersistentLast := by
  rw [arithmeticCharts_iff_last]
  constructor
  · rintro ⟨B,hb,h⟩
    exact ⟨B,hb,fun d _ => h d⟩
  · rintro ⟨B,hb,h⟩
    let G := fun d => max (B d) (max (scale d) (price d))
    refine ⟨G,Primrec.nat_max.to_comp.comp hb
      (Primrec.nat_max.to_comp.comp scale_comp price_computable),?_⟩
    intro d m hm
    apply Bool.eq_false_iff.mpr
    intro ht
    have hk : scale d ≤ G d := (le_max_left _ _).trans (le_max_right _ _)
    have hp : price d ≤ G d := (le_max_right _ _).trans (le_max_right _ _)
    have hu : B d ≤ G d := le_max_left _ _
    have hl := (((test_iff _ _ _).mp ht).narrow hk (hp.trans_lt hm)).1.1.live
    exact Bool.false_ne_true ((h d hl m (hu.trans_lt hm)).symm.trans (test_mono hu ht))

theorem arithmeticCharts_iff_cover : ArithmeticCharts ↔ PersistentCover := cover_iff

theorem arithmeticCharts_of_persistentLast : PersistentLast → ArithmeticCharts :=
  arithmeticCharts_iff_persistent.mpr

theorem fromPersistentLast (h : PersistentLast) : SkolemPositivity.Statement :=
  fromChartsOnly (arithmeticCharts_of_persistentLast h)

theorem fromPersistentCover (h : PersistentCover) : SkolemPositivity.Statement :=
  fromChartsOnly (of_cover h)

end Row31

#print axioms Row31.Ladder.seed_spec
#print axioms Row31.Ladder.seed_comp
#print axioms Row31.Ladder.point_spec
#print axioms Row31.Ladder.pointAsk_partrec
#print axioms Row31.Ladder.respond_total
#print axioms Row31.Ladder.respond_partrec
#print axioms Row31.Ladder.homogeneous_margin
#print axioms Row31.Ladder.Atlas.charts
#print axioms Row31.Ladder.test_comp
#print axioms Row31.Ladder.test_iff
#print axioms Row31.arithmeticCharts_iff_persistent
#print axioms Row31.arithmeticCharts_of_persistentLast
#print axioms Row31.fromPersistentLast
#print axioms Row31.fromPersistentCover
