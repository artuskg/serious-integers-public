import Mathlib
import SharpMordellConjecture
import SkolemPositivity
import SkolemProblem
import TorsionConjecture
import VojtaConjecture
import ZilberPinkConjecture
import ZilberPinkHeights
import LangSilvermanConjecture
import BogomolovMiyaokaYau
import UniformMordellCountSharp

/-!
# Direct arrows and internal conjunct collapses in the remaining archive files

Every theorem below is proved against the unmodified archive modules.  No `*.statement`
placeholder is used: archive conjuncts appear only as hypotheses.

* `SharpMordellConjecture.Statement` is equivalent to the conjunction of 12 of its 26 leaf
  conjuncts (`sharpMordell_statement_iff_core`), and the computability halves of the two
  diagonal conjuncts are unconditional (`sharpMordell_statement_iff_reduced_core`).
* `SkolemPositivity.Statement` is equivalent to 7 of its 10 conjuncts
  (`skolemPositivity_statement_iff_core`).
* `SkolemProblem.Statement` is equivalent to six of its seven conjuncts: `SkolemDecidable`
  follows from `SkolemZeroSet` (`skolemProblem_statement_iff_core`).
* `TorsionConjecture.TorsionPoints.CMFieldProperties` holds unconditionally
  (`torsion_cmFieldProperties`), so `TorsionConjecture.Statement` is equivalent to `Torsion`
  (`torsion_statement_iff`).
* `VojtaConjecture.Statement` is equivalent to its first conjunct
  (`vojta_statement_iff_explicit`).
* `ZilberPinkConjecture.Statement` is equivalent to its two effective bounds plus the
  well-definedness clauses; `OptFinite` and `AtypFinite` are derived, pure and mixed
  (`zilberPink_statement_iff_core`).  With pure well-definedness, `ZilberPinkHeights.Statement`
  gives `PureShimura.ZilberPink` (`zilberPinkHeights_statement_implies_pure_zilberPink`).
* The first clause of `LangSilvermanConjecture`'s `OverGround` follows from its second
  (`langSilverman_overGround_of_core`, `langSilverman_statement_iff_core`).
* Inside `BogomolovMiyaokaYau`'s `BoundsWith g d ε A` (`2 ≤ g`, `0 ≤ ε`) the first two
  inequalities follow from the finiteness clause and the two `tau` inequalities
  (`bmy_boundsWith_iff_core`).
* Comparison file `UniformMordellCountSharp`: given `Count`, the hypothesis of `Model` is never
  met over a field of degree `d` with `g + d + 5 ≤ ack 18 (g + 4)`
  (`uniformMordellCountSharp_model_hypothesis_empty_of_count`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

namespace FableRemainingArchive

section SharpMordellCollapse

open SharpMordellConjecture SharpMordellConjecture.Arithmetic
  SharpMordellConjecture.Arithmetic.SmoothCurve


/-! ### Ackermann / jump domination for the `SharpMordellConjecture` copy of `jump` -/

-- Growth condition used below for `G : ℕ → ℕ`: `Monotone G ∧ ∀ x, x + 2 ≤ G x`.  It is written
-- out in every statement, so that this file defines no predicate of its own.

private theorem sm_self_le_iterate {G : ℕ → ℕ} (hle : ∀ x : ℕ, x ≤ G x) :
    ∀ (k x : ℕ), x ≤ G^[k] x
  | 0, _ => le_rfl
  | k + 1, x => by
      rw [Function.iterate_succ_apply']
      exact (sm_self_le_iterate hle k x).trans (hle _)

private theorem sm_iterate_mono_steps {G : ℕ → ℕ} (hle : ∀ x : ℕ, x ≤ G x)
    {m n : ℕ} (hmn : m ≤ n) (x : ℕ) :
    G^[m] x ≤ G^[n] x := by
  have hsplit : n = (n - m) + m := (Nat.sub_add_cancel hmn).symm
  rw [hsplit, Function.iterate_add_apply]
  exact sm_self_le_iterate hle (n - m) (G^[m] x)

private theorem sm_le_jump {G : ℕ → ℕ} (hG : Monotone G ∧ ∀ x : ℕ, x + 2 ≤ G x) (x : ℕ) :
    G x ≤ VojtaInequality.EffectiveForm.jump G x := by
  have hle : ∀ z : ℕ, z ≤ G z := fun z => by
    have hz := hG.2 z
    omega
  have h1 : 1 ≤ G^[99] x := by
    have h := sm_iterate_mono_steps hle (by decide : 1 ≤ 99) x
    have hx : 2 ≤ G^[1] x := by
      change 2 ≤ G x
      have := hG.2 x
      omega
    omega
  change G^[1] x ≤ G^[G^[99] x] x
  exact sm_iterate_mono_steps hle h1 x

private theorem sm_growth_jump {G : ℕ → ℕ} (hG : Monotone G ∧ ∀ x : ℕ, x + 2 ≤ G x) :
    Monotone (VojtaInequality.EffectiveForm.jump G) ∧ ∀ x : ℕ, x + 2 ≤ VojtaInequality.EffectiveForm.jump G x := by
  have hle : ∀ z : ℕ, z ≤ G z := fun z => by
    have hz := hG.2 z
    omega
  refine ⟨?_, ?_⟩
  · intro a b hab
    have h99 : G^[99] a ≤ G^[99] b := (hG.1.iterate 99) hab
    have hstep1 : G^[G^[99] a] a ≤ G^[G^[99] a] b := (hG.1.iterate (G^[99] a)) hab
    have hstep2 : G^[G^[99] a] b ≤ G^[G^[99] b] b := sm_iterate_mono_steps hle h99 b
    exact hstep1.trans hstep2
  · intro x
    exact (hG.2 x).trans (sm_le_jump hG x)

private theorem sm_le_jump_iterate :
    ∀ (r : ℕ) {G : ℕ → ℕ}, (Monotone G ∧ ∀ x : ℕ, x + 2 ≤ G x) → ∀ x : ℕ,
      G x ≤ VojtaInequality.EffectiveForm.jump^[r] G x
  | 0, _, _, _ => le_rfl
  | r + 1, G, hG, x => by
      rw [Function.iterate_succ_apply]
      exact (sm_le_jump hG x).trans (sm_le_jump_iterate r (sm_growth_jump hG) x)

private theorem sm_growth_base : Monotone (fun b : ℕ => ack (4 * b + 21) (b + 5)) ∧ ∀ x : ℕ, x + 2 ≤ (fun b : ℕ => ack (4 * b + 21) (b + 5)) x := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact ack_le_ack (by omega) (by omega)
  · intro x
    have hlt : x + 5 < ack (4 * x + 21) (x + 5) := lt_ack_right (4 * x + 21) (x + 5)
    show x + 2 ≤ ack (4 * x + 21) (x + 5)
    omega

/-- Constant comparison: every Ackermann constant `ack m (s + 5)` with `m ≤ 21` used in
`SharpMordellConjecture` is dominated by every nested bound `nestedBound r s`. -/
theorem sharpMordell_ack_le_nestedBound (m r s : ℕ) (hm : m ≤ 21) :
    ack m (s + 5) ≤ MilnorWood.nestedBound r s := by
  have h1 : ack m (s + 5) ≤ ack (4 * s + 21) (s + 5) :=
    ack_mono_left (s + 5) (by omega : m ≤ 4 * s + 21)
  exact h1.trans (sm_le_jump_iterate r sm_growth_base s)


/-! ### Auxiliary real-arithmetic and conductor facts -/

private theorem sm_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  have h' : ((1 : ℤ) : ℝ) ≤ ((|NumberField.discr F| : ℤ) : ℝ) := by exact_mod_cast h
  simpa using h'

private theorem sm_conductor_nonneg {F : Type} [Field F] [NumberField F] (P : Pair F) :
    0 ≤ P.conductor := by
  unfold Pair.conductor
  apply div_nonneg
  · apply add_nonneg
    · exact finsum_nonneg fun l => finsum_nonneg fun _ => Real.log_natCast_nonneg _
    · exact sm_log_abs_discr_nonneg F
  · exact Nat.cast_nonneg _

private theorem sm_exists_scale (a b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, a ≤ s ∧ b ≤ s ∧ 1 / ((s : ℝ) + 1) ≤ ε := by
  refine ⟨a + b + ⌈1 / ε⌉₊, by omega, by omega, ?_⟩
  have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈1 / ε⌉₊ : ℝ) ≤ ((a + b + ⌈1 / ε⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_add_left _ _)
  have h3 : 1 / ε ≤ ((a + b + ⌈1 / ε⌉₊ : ℕ) : ℝ) := h1.trans h2
  rw [div_le_iff₀ hε] at h3
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private theorem sm_degree_of_hasHeight (hS : SplittingProperties) (Φ : PointedFamily) {ν ν' : ℕ}
    (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k m : ℕ)
    {F : Type} [Field F] [NumberField F] (P : Pair F) (w : ℝ)
    (h : Φ.HasHeight s r k m P w) : P.degree = m := by
  obtain ⟨E, _, _, _, σ, -⟩ := h
  exact ((hS F P E).1 m σ).symm

/-! ### Internal collapses of `SharpMordellConjecture.Statement` -/

/-- `Comparable` is a formal consequence of `WeilOfDiscs ∧ DiscsOfWeil`. -/
theorem sharpMordell_comparable_of_weilOfDiscs_discsOfWeil
    (hW : WeilOfDiscs) (hD : DiscsOfWeil) : Comparable := by
  intro Φ Φ' g m hgm
  obtain ⟨c₁, h₁⟩ := hW g m hgm Φ.toPointedFamily Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.ample Φ.pos
    Φ.presentation
  obtain ⟨c₂, h₂⟩ := hD g m hgm Φ'.toPointedFamily Φ'.ν Φ'.ν' Φ'.s Φ'.r Φ'.k Φ'.ample Φ'.pos
    Φ'.presentation
  refine ⟨c₂ + c₁, fun F _ _ P w w' hg hw hw' => ?_⟩
  have h := h₁ F P w hg hw (w' + c₂) (h₂ F P w' hg hw')
  linarith

/-- `Least` is a formal consequence of `Complete ∧ WeilOfDiscs ∧ DiscMordell G`. -/
theorem sharpMordell_least_of_complete_weilOfDiscs_discMordell {G : ℕ → ℕ}
    (hC : Complete) (hW : WeilOfDiscs) (hM : DiscMordell G) : SharpMordellConjecture.Least := by
  intro F _ _ P hP
  obtain ⟨N, Φ, hΦ⟩ := hC P.C.genus P.degree hP
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := hW P.C.genus P.degree hP (Φ i).toPointedFamily (Φ i).ν (Φ i).ν' (Φ i).s
    (Φ i).r (Φ i).k (Φ i).ample (Φ i).pos (Φ i).presentation
  have hbdd : BddBelow {h | P.DiscLe h} := by
    refine ⟨w - c, ?_⟩
    intro h hh
    have := hc F P w rfl hw h hh
    linarith
  have hne : {h | P.DiscLe h}.Nonempty :=
    ⟨_, hM (max (Module.finrank ℚ F) (P.C.genus + P.degree)) F P (le_max_left _ _)
      (le_max_right _ _)⟩
  exact isGLB_csInf hne hbdd

/-- `DiscIsPsi` is a formal consequence of `WeilOfDiscs ∧ DiscsOfWeil ∧ Least ∧ SplittingProperties`. -/
theorem sharpMordell_discIsPsi_of_core (hW : WeilOfDiscs) (hD : DiscsOfWeil)
    (hL : SharpMordellConjecture.Least) (hS : SplittingProperties) : DiscIsPsi := by
  intro γ n hn hγ Φ
  have hgm : 2 < 2 * γ + (n - 1) := by omega
  obtain ⟨c₁, h₁⟩ := hW γ (n - 1) hgm Φ.toPointedFamily Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.ample Φ.pos
    Φ.presentation
  obtain ⟨c₂, h₂⟩ := hD γ (n - 1) hgm Φ.toPointedFamily Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.ample Φ.pos
    Φ.presentation
  refine ⟨max c₁ c₂, fun F _ _ P w hg hw => ?_⟩
  have hdeg : P.degree = n - 1 := sm_degree_of_hasHeight hS _ _ _ _ _ P w hw
  have hP : 2 < 2 * P.C.genus + P.degree := by rw [hg, hdeg]; exact hgm
  have hglb := hL F P hP
  have hup : discHeight F P ≤ w + c₂ := hglb.1 (h₂ F P w hg hw)
  have hlb : w - c₁ ∈ lowerBounds {h | P.DiscLe h} := by
    intro h hh
    have := h₁ F P w hg hw h hh
    linarith
  have hlow : w - c₁ ≤ discHeight F P := hglb.2 hlb
  have m1 := le_max_left c₁ c₂
  have m2 := le_max_right c₁ c₂
  rw [abs_le]
  constructor <;> linarith

/-- `PsiOfOne` is a formal consequence of `Comparable ∧ SplittingProperties`. -/
theorem sharpMordell_psiOfOne_of_comparable (hCmp : Comparable) (hS : SplittingProperties) :
    PsiOfOne := by
  intro γ n hn hγ h hpsi Ψ
  obtain ⟨Φ, ν, ν', s, r, k, c, hamp, -, hk, hpres, hΦ⟩ := hpsi
  have hgm : 2 < 2 * γ + (n - 1) := by omega
  obtain ⟨c₁, h₁⟩ := hCmp ⟨Φ, ν, ν', s, r, k, hamp, hk, hpres⟩ Ψ γ (n - 1) hgm
  obtain ⟨c₂, h₂⟩ := hCmp Ψ ⟨Φ, ν, ν', s, r, k, hamp, hk, hpres⟩ γ (n - 1) hgm
  refine ⟨c + max c₁ c₂, fun F _ _ P w' hg hw' => ?_⟩
  have hdeg : P.degree = n - 1 := sm_degree_of_hasHeight hS _ _ _ _ _ P w' hw'
  obtain ⟨w, hw, hhw⟩ := hΦ F P hg hdeg
  have e₁ : w ≤ w' + c₁ := h₁ F P w w' hg hw hw'
  have e₂ : w' ≤ w + c₂ := h₂ F P w' w hg hw' hw
  have e₃ := abs_le.mp hhw
  have m1 := le_max_left c₁ c₂
  have m2 := le_max_right c₁ c₂
  rw [abs_le]
  constructor <;> linarith

/-- `PsiExists` is a formal consequence of `DiscIsPsi ∧ Complete ∧ SplittingProperties`
(the witness is `discHeight`). -/
theorem sharpMordell_psiExists_of_core (hDP : DiscIsPsi) (hC : Complete)
    (hS : SplittingProperties) : PsiExists := by
  intro γ n hn hγ
  have hgm : 2 < 2 * γ + (n - 1) := by omega
  refine ⟨discHeight, hDP γ n hn hγ, fun h' => ⟨fun hh' => ?_, fun hex => ?_⟩⟩
  · obtain ⟨N, Φ, hΦ⟩ := hC γ (n - 1) hgm
    choose c hc using fun i => hh' (Φ i)
    choose d hd using fun i => hDP γ n hn hγ (Φ i)
    refine ⟨∑ i, (|c i| + |d i|), fun F _ _ P hg hdeg => ?_⟩
    obtain ⟨i, w, hw⟩ := hΦ F P hg hdeg
    have e₁ := abs_le.mp (hc i F P w hg hw)
    have e₂ := abs_le.mp (hd i F P w hg hw)
    have hsum : |c i| + |d i| ≤ ∑ j, (|c j| + |d j|) :=
      Finset.single_le_sum (f := fun j => |c j| + |d j|) (fun j _ => by positivity)
        (Finset.mem_univ i)
    have hc' := le_abs_self (c i)
    have hd' := le_abs_self (d i)
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨c, hc⟩ := hex
    intro Ψ
    obtain ⟨d, hd⟩ := hDP γ n hn hγ Ψ
    refine ⟨c + d, fun F _ _ P w hg hw => ?_⟩
    have hdeg : P.degree = n - 1 := sm_degree_of_hasHeight hS _ _ _ _ _ P w hw
    have e₁ := abs_le.mp (hc F P hg hdeg)
    have e₂ := abs_le.mp (hd F P w hg hw)
    rw [abs_le]
    constructor <;> linarith

/-- `SharpMordellAllWith G` is a formal consequence of
`DiscIsPsi ∧ Complete ∧ DiscMordell G ∧ Least`. -/
theorem sharpMordell_allWith_of_core {G : ℕ → ℕ} (hDP : DiscIsPsi) (hC : Complete)
    (hM : DiscMordell G) (hL : SharpMordellConjecture.Least) : SharpMordellAllWith G := by
  intro γ n hn hγ h hh
  have hgm : 2 < 2 * γ + (n - 1) := by omega
  obtain ⟨N, Φ, hΦ⟩ := hC γ (n - 1) hgm
  choose c hc using fun i => hh (Φ i)
  choose d hd using fun i => hDP γ n hn hγ (Φ i)
  refine ⟨∑ i, (|c i| + |d i|), fun s F _ _ hF hs P hg hdeg => ?_⟩
  obtain ⟨i, w, hw⟩ := hΦ F P hg hdeg
  have e₁ := abs_le.mp (hc i F P w hg hw)
  have e₂ := abs_le.mp (hd i F P w hg hw)
  have hsum : |c i| + |d i| ≤ ∑ j, (|c j| + |d j|) :=
    Finset.single_le_sum (f := fun j => |c j| + |d j|) (fun j _ => by positivity)
      (Finset.mem_univ i)
  have hP : 2 < 2 * P.C.genus + P.degree := by rw [hg, hdeg]; exact hgm
  have hdisc : discHeight F P ≤ (1 + 1 / ((s : ℝ) + 1)) * P.conductor + G s :=
    (hL F P hP).1 (hM s F P hF (by rw [hg, hdeg]; omega))
  have hc' := le_abs_self (c i)
  have hd' := le_abs_self (d i)
  linarith

/-- `SharpMordellAllWith` is monotone in the constant function. -/
theorem sharpMordell_allWith_mono {G G' : ℕ → ℕ} (hG : ∀ s, G s ≤ G' s)
    (H : SharpMordellAllWith G) : SharpMordellAllWith G' := by
  intro γ n hn hγ h hh
  obtain ⟨c, hc⟩ := H γ n hn hγ h hh
  refine ⟨c, fun s F _ _ hF hs P hP hdeg => ?_⟩
  have h1 := hc s F hF hs P hP hdeg
  have hG' : (G s : ℝ) ≤ (G' s : ℝ) := by exact_mod_cast hG s
  linarith

/-- `SharpMordellAll` (the `ε`-form) is a formal consequence of any `SharpMordellAllWith G`. -/
theorem sharpMordell_all_of_allWith {G : ℕ → ℕ} (hA : SharpMordellAllWith G) :
    SharpMordellAll := by
  intro γ n r hn hr hγ ε hε h hh
  obtain ⟨c, hc⟩ := hA γ n hn hγ h hh
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := sm_exists_scale r (γ + n) hε
  refine ⟨G s + c, fun F _ _ hF P hg hdeg => ?_⟩
  have h1 := hc s F (hF.trans hs₁) (by omega) P hg hdeg
  have hcond := sm_conductor_nonneg P
  have h2 : (1 + 1 / ((s : ℝ) + 1)) * P.conductor ≤ (1 + ε) * P.conductor :=
    mul_le_mul_of_nonneg_right (by linarith) hcond
  linarith

/-- `SharpMordell` follows from `PsiOfOne ∧ SharpMordellAll`. -/
theorem sharpMordell_sharpMordell_of_psiOfOne_all (hP1 : PsiOfOne) (hA : SharpMordellAll) :
    SharpMordell := by
  intro γ n r hn hr hγ ε hε h hh
  exact hA γ n r hn hr hγ ε hε h (hP1 γ n hn hγ h hh)

/-- `SharpMordellWith G` follows from `PsiOfOne ∧ SharpMordellAllWith G`. -/
theorem sharpMordell_with_of_psiOfOne_allWith {G : ℕ → ℕ} (hP1 : PsiOfOne)
    (hA : SharpMordellAllWith G) : SharpMordellWith G := by
  intro γ n hn hγ h hh
  exact hA γ n hn hγ h (hP1 γ n hn hγ h hh)

/-- `SharpMordellExplicit G` is a formal consequence of `DiscIsPsi ∧ DiscMordell G ∧ Least`. -/
theorem sharpMordell_explicit_of_core {G : ℕ → ℕ} (hDP : DiscIsPsi) (hM : DiscMordell G)
    (hL : SharpMordellConjecture.Least) : SharpMordellExplicit G := by
  intro γ n hn hγ
  refine ⟨hDP γ n hn hγ, fun r s ε hrs hs hε F _ _ hF P hg hdeg => ?_⟩
  have hP : 2 < 2 * P.C.genus + P.degree := by rw [hg, hdeg]; omega
  have hdisc : discHeight F P ≤ (1 + 1 / ((s : ℝ) + 1)) * P.conductor + G s :=
    (hL F P hP).1 (hM s F P (hF.trans hrs) (by rw [hg, hdeg]; omega))
  have hcond := sm_conductor_nonneg P
  have hs' : 1 / ((s : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    exact hε
  have h2 : (1 + 1 / ((s : ℝ) + 1)) * P.conductor ≤ (1 + ε) * P.conductor :=
    mul_le_mul_of_nonneg_right (by linarith) hcond
  linarith

/-- `SharpMordellDisc G'` is a formal consequence of `DiscMordell G ∧ Least` when `G ≤ G'`. -/
theorem sharpMordell_disc_of_core {G G' : ℕ → ℕ} (hGG : ∀ s, G s ≤ G' s) (hM : DiscMordell G)
    (hL : SharpMordellConjecture.Least) : SharpMordellDisc G' := by
  intro s F _ _ P hF hP hs
  have h1 : discHeight F P ≤ (1 + 1 / ((s : ℝ) + 1)) * P.conductor + G s :=
    (hL F P hP).1 (hM s F P hF hs)
  have h2 : (G s : ℝ) ≤ (G' s : ℝ) := by exact_mod_cast hGG s
  linarith


private theorem sm_canonicalLe_mono {F : Type} [Field F] {C : SmoothCurve F} [NumberField F]
    (x : C.Point) (T : Set C.X) (m : ℕ) {h h' : ℝ} (hh : h ≤ h') (H : CanonicalLe x T m h) :
    CanonicalLe x T m h' := by
  intro t s a s' a' ht hs hs' hfin
  exact (H t s a s' a' ht hs hs' hfin).trans hh

private theorem sm_divisorFormsAt_mono {g n d : ℕ} {ε B B' : ℝ} (hB : B ≤ B')
    (H : DivisorFormsAt g n d ε B) : DivisorFormsAt g n d ε B' := by
  intro F E _ _ _ _ _ P σ S hd hg hgood m hm
  refine sm_canonicalLe_mono _ _ _ ?_ (H F E P σ S hd hg hgood m hm)
  have hnn : (0 : ℝ) ≤ (m : ℝ) * (Module.finrank F E : ℝ) := by positivity
  have hbound : bound S (1 + ε) (1 + ε) B ≤ bound S (1 + ε) (1 + ε) B' := by
    unfold bound
    linarith
  exact mul_le_mul_of_nonneg_left hbound hnn

/-- `DivisorForms` (nested-bound constants) is a formal consequence of
`DivisorAckermannBounds` (Ackermann constants). -/
theorem sharpMordell_divisorForms_of_divisorAckermannBounds (hD : DivisorAckermannBounds) :
    DivisorForms := by
  intro s n
  refine ⟨fun hn hns => ?_, fun g hg hgn => ?_⟩
  · refine sm_divisorFormsAt_mono ?_ ((hD s n).1 hn hns)
    have h : ((ack 16 (s + 5) : ℕ) : ℝ) ≤ ((MilnorWood.nestedBound 24 s : ℕ) : ℝ) := by
      exact_mod_cast sharpMordell_ack_le_nestedBound 16 24 s (by decide)
    linarith
  · refine sm_divisorFormsAt_mono ?_ ((hD s n).2 g hg hgn)
    have h : ((ack 19 (s + 5) : ℕ) : ℝ) ≤ ((MilnorWood.nestedBound 23 s : ℕ) : ℝ) := by
      exact_mod_cast sharpMordell_ack_le_nestedBound 19 23 s (by decide)
    linarith

private theorem sm_pointed_arith {L k e f m sb sS D A c ε δ d : ℝ}
    (hk : 0 < k) (hf : 0 < f) (hm : 0 ≤ m) (he : e = f * m) (he0 : 0 < e)
    (hb0 : 0 ≤ sb) (hbS : sb ≤ sS) (hD : 0 ≤ D) (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε) (hfd : f ≤ d)
    (hA : 0 ≤ A) (hw : L / (k * e) ≤ (1 + δ) * ((sb + D) / f) + A + c) :
    L ≤ k * m * ((1 + ε) * sS + (1 + ε) * D + d * (A + |c|)) := by
  have hke : 0 < k * e := mul_pos hk he0
  have h1 : L ≤ ((1 + δ) * ((sb + D) / f) + A + c) * (k * e) := (div_le_iff₀ hke).mp hw
  have hcancel : (sb + D) / f * f = sb + D := div_mul_cancel₀ _ hf.ne'
  have h2 : ((1 + δ) * ((sb + D) / f) + A + c) * (k * e) =
      k * m * ((1 + δ) * (sb + D) + f * (A + c)) := by
    rw [he]
    linear_combination (1 + δ) * k * m * hcancel
  have h3 : (1 + δ) * (sb + D) ≤ (1 + ε) * (sS + D) := by
    have a1 : (1 + δ) * (sb + D) ≤ (1 + δ) * (sS + D) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a2 : (1 + δ) * (sS + D) ≤ (1 + ε) * (sS + D) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h4 : f * (A + c) ≤ d * (A + |c|) := by
    have hc := le_abs_self c
    have hc0 := abs_nonneg c
    have a1 : f * (A + c) ≤ f * (A + |c|) := mul_le_mul_of_nonneg_left (by linarith) hf.le
    have a2 : f * (A + |c|) ≤ d * (A + |c|) := mul_le_mul_of_nonneg_right hfd (by linarith)
    linarith
  have hkm : 0 ≤ k * m := mul_nonneg hk.le hm
  have h5 : k * m * ((1 + δ) * (sb + D) + f * (A + c)) ≤
      k * m * ((1 + ε) * sS + (1 + ε) * D + d * (A + |c|)) :=
    mul_le_mul_of_nonneg_left (by linarith) hkm
  linarith

/-- All pointed-height statements `PointedHeight g n` (`2 < 2g + n`) are formal consequences of
`WeilOfDiscs ∧ DiscMordell G ∧ SplittingProperties`; the `FiniteModuli` hypothesis is not used. -/
theorem sharpMordell_pointedHeight_of_core {G : ℕ → ℕ} (hW : WeilOfDiscs) (hM : DiscMordell G)
    (hS : SplittingProperties) : ∀ g n : ℕ, 2 < 2 * g + n → PointedHeight g n := by
  intro g n hgn Φ ν ν' s r k hamp _ hk hpres d ε hε
  obtain ⟨c, hc⟩ := hW g n hgn Φ ν ν' s r k hamp hk hpres
  obtain ⟨s₀, hs₁, hs₂, hs₃⟩ := sm_exists_scale d (g + n) hε
  refine ⟨d * (G s₀ + |c|), ?_⟩
  intro F E _ _ _ _ _ P σ S hd hg hgood t i a b hpb hpre ha hb
  have hH : Φ.HasHeight s r k n P
      ((Height.logHeight a - Height.logHeight b) / (k * Module.finrank ℚ E)) :=
    ⟨E, inferInstance, inferInstance, inferInstance, σ, t, i, a, b, hpb, hpre, ha, hb, rfl⟩
  have hdeg : P.degree = n := ((hS F P E).1 n σ).symm
  have hDisc := hM s₀ F P (hd.trans hs₁) (by rw [hg, hdeg]; exact hs₂)
  have hw := hc F P _ hg hH _ hDisc
  have hsub : P.bad ⊆ (S : Set _) := by
    intro l hl
    by_contra hlS
    exact hl (hgood l hlS)
  have hfin : P.bad.Finite := S.finite_toSet.subset hsub
  have hbS : (∑ᶠ l ∈ P.bad, Real.log (Ideal.absNorm l.asIdeal)) ≤
      ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => Real.log_natCast_nonneg _)
    intro l hl
    exact hsub (hfin.mem_toFinset.mp hl)
  have hb0 : (0 : ℝ) ≤ ∑ᶠ l ∈ P.bad, Real.log (Ideal.absNorm l.asIdeal) :=
    finsum_nonneg fun l => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hfpos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F)
  have hepos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ E)
  have hmul : (Module.finrank ℚ E : ℝ) = (Module.finrank ℚ F : ℝ) * (Module.finrank F E : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have hfd : (Module.finrank ℚ F : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hδ0 : (0 : ℝ) ≤ 1 / ((s₀ : ℝ) + 1) := by positivity
  exact sm_pointed_arith hkpos hfpos (Nat.cast_nonneg _) hmul hepos hb0 hbS
    (sm_log_abs_discr_nonneg F) hδ0 hs₃ hfd (Nat.cast_nonneg _) hw

/-! ### The whole statement from twelve core conjuncts -/

/-- **Internal collapse.** `SharpMordellConjecture.Statement` has 26 leaf conjuncts; the
following 12 imply the other 14 (and hence the whole statement). -/
theorem sharpMordell_statement_of_core
    (hFB : FiniteBad) (hC : Complete) (hDW : DiscsOfWeil)
    (hM : DiscMordell fun s => ack 19 (s + 5))
    (hH : HeightAckermannBounds) (hCan : CanonicalAckermannBounds)
    (hDiv : DivisorAckermannBounds) (hW : WeilOfDiscs) (hPF : PsiFibre)
    (hS : SplittingProperties) (hR1 : MilnorWood.PointHeightDiagonal)
    (hR2 : MilnorWood.PairHeightDiagonal) : SharpMordellConjecture.Statement := by
  have hL : SharpMordellConjecture.Least :=
    sharpMordell_least_of_complete_weilOfDiscs_discMordell hC hW hM
  have hDP : DiscIsPsi := sharpMordell_discIsPsi_of_core hW hDW hL hS
  have hCmp : Comparable := sharpMordell_comparable_of_weilOfDiscs_discsOfWeil hW hDW
  have hP1 : PsiOfOne := sharpMordell_psiOfOne_of_comparable hCmp hS
  have hAW : SharpMordellAllWith fun s => ack 19 (s + 5) :=
    sharpMordell_allWith_of_core hDP hC hM hL
  have hdom : ∀ s, (fun s => ack 19 (s + 5)) s ≤ MilnorWood.nestedBound 24 s :=
    fun s => sharpMordell_ack_le_nestedBound 19 24 s (by decide)
  have hAll : SharpMordellAll := sharpMordell_all_of_allWith hAW
  exact ⟨⟨sharpMordell_explicit_of_core hDP hM hL, hAW⟩,
    ⟨sharpMordell_psiExists_of_core hDP hC hS, hAll, hFB⟩,
    ⟨hC, hCmp, hP1, sharpMordell_allWith_mono hdom hAW⟩,
    ⟨hDP, sharpMordell_disc_of_core hdom hM hL, hDW, hL⟩,
    ⟨sharpMordell_with_of_psiOfOne_allWith hP1 hAW, hM, hH, hCan, hDiv⟩,
    ⟨hW, hPF, sharpMordell_sharpMordell_of_psiOfOne_all hP1 hAll⟩,
    ⟨sharpMordell_pointedHeight_of_core hW hM hS,
      sharpMordell_divisorForms_of_divisorAckermannBounds hDiv, hS⟩,
    ⟨hR1, hR2⟩⟩

/-- `SharpMordellConjecture.Statement` is equivalent to the conjunction of its twelve core
leaf conjuncts. -/
theorem sharpMordell_statement_iff_core :
    SharpMordellConjecture.Statement ↔
      (FiniteBad ∧ Complete ∧ DiscsOfWeil ∧ (DiscMordell fun s => ack 19 (s + 5)) ∧
        HeightAckermannBounds ∧ CanonicalAckermannBounds ∧ DivisorAckermannBounds ∧
        WeilOfDiscs ∧ PsiFibre ∧ SplittingProperties ∧ MilnorWood.PointHeightDiagonal ∧
        MilnorWood.PairHeightDiagonal) := by
  constructor
  · intro h
    obtain ⟨-, ⟨-, -, hFB⟩, ⟨hC, -, -, -⟩, ⟨-, -, hDW, -⟩, ⟨-, hM, hH, hCan, hDiv⟩,
      ⟨hW, hPF, -⟩, ⟨-, -, hS⟩, ⟨hR1, hR2⟩⟩ := h
    exact ⟨hFB, hC, hDW, hM, hH, hCan, hDiv, hW, hPF, hS, hR1, hR2⟩
  · rintro ⟨hFB, hC, hDW, hM, hH, hCan, hDiv, hW, hPF, hS, hR1, hR2⟩
    exact sharpMordell_statement_of_core hFB hC hDW hM hH hCan hDiv hW hPF hS hR1 hR2


end SharpMordellCollapse

section SharpMordellComputability

open SharpMordellConjecture SharpMordellConjecture.Arithmetic
  SharpMordellConjecture.Arithmetic.SmoothCurve


private theorem sm_computable_iterate {G : ℕ → ℕ} (hG : Computable G) :
    Computable (fun p : ℕ × ℕ => G^[p.1] p.2) := by
  have h : Computable (fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) p.2 (fun _ IH => G IH) p.1) :=
    Computable.nat_rec (f := fun p : ℕ × ℕ => p.1) (g := fun p : ℕ × ℕ => p.2)
      (h := fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => G q.2)
      Computable.fst Computable.snd (hG.comp (Computable.snd.comp Computable.snd)).to₂
  refine h.of_eq ?_
  rintro ⟨n, b⟩
  show Nat.rec (motive := fun _ => ℕ) b (fun _ IH => G IH) n = G^[n] b
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]

private theorem sm_computable_jump {G : ℕ → ℕ} (hG : Computable G) :
    Computable (VojtaInequality.EffectiveForm.jump G) := by
  have hiter := sm_computable_iterate hG
  have h99 : Computable (fun b : ℕ => G^[99] b) :=
    hiter.comp ((Computable.const 99).pair Computable.id)
  exact hiter.comp (h99.pair Computable.id)

/-- Unconditional: every nested bound of `SharpMordellConjecture` is computable. -/
theorem sharpMordell_computable_nestedBound (n : ℕ) : Computable (MilnorWood.nestedBound n) := by
  induction n with
  | zero =>
    have h1 : Computable (fun b : ℕ => 4 * b + 21) :=
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
        (Primrec.const 21)).to_comp
    have h2 : Computable (fun b : ℕ => b + 5) :=
      (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp
    exact computable₂_ack.comp h1 h2
  | succ n ih =>
    have h := sm_computable_jump ih
    unfold MilnorWood.nestedBound at h ⊢
    rw [Function.iterate_succ_apply']
    exact h

/-- `PointHeightDiagonal` reduces to its arithmetic half. -/
theorem sharpMordell_pointHeightDiagonal_iff :
    MilnorWood.PointHeightDiagonal ↔
      ∀ s g : ℕ, 0 < g → g ≤ s →
        MilnorWood.PointHeightAt g s (1 / (s + 1)) (MilnorWood.nestedBound 22 s) :=
  ⟨fun h => h.2, fun h => ⟨sharpMordell_computable_nestedBound 22, h⟩⟩

/-- `PairHeightDiagonal` reduces to its arithmetic half. -/
theorem sharpMordell_pairHeightDiagonal_iff :
    MilnorWood.PairHeightDiagonal ↔ MilnorWood.PairHeightWith (MilnorWood.nestedBound 23) :=
  ⟨fun h => h.2, fun h => ⟨sharpMordell_computable_nestedBound 23, h⟩⟩


/-- `SharpMordellConjecture.Statement` in fully reduced form: 12 leaf conjuncts, with the two
computability clauses of the diagonal conjuncts discharged. -/
theorem sharpMordell_statement_iff_reduced_core :
    SharpMordellConjecture.Statement ↔
      (FiniteBad ∧ Complete ∧ DiscsOfWeil ∧ (DiscMordell fun s => ack 19 (s + 5)) ∧
        HeightAckermannBounds ∧ CanonicalAckermannBounds ∧ DivisorAckermannBounds ∧
        WeilOfDiscs ∧ PsiFibre ∧ SplittingProperties ∧
        (∀ s g : ℕ, 0 < g → g ≤ s →
          MilnorWood.PointHeightAt g s (1 / (s + 1)) (MilnorWood.nestedBound 22 s)) ∧
        MilnorWood.PairHeightWith (MilnorWood.nestedBound 23)) := by
  rw [sharpMordell_statement_iff_core, sharpMordell_pointHeightDiagonal_iff,
    sharpMordell_pairHeightDiagonal_iff]

end SharpMordellComputability

section SkolemPositivityCollapse

open SkolemPositivity SkolemPositivity.Arithmetic.Roth.Positivity
  SkolemPositivity.Arithmetic.Roth.Subspace


private theorem sp_classesSatisfy_mono
    {P P' : (s : ℕ) → (Fin s → ℂ) → (Fin s → Polynomial ℂ) → Prop}
    (hPP : ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ), P s β Q → P' s β Q)
    {k : ℕ} {u : ℕ → ℤ} (h : ClassesSatisfy P k u) : ClassesSatisfy P' k u :=
  fun r hr s β Q hform hs => hPP s β Q (h r hr s β Q hform hs)

/-- `PositivityDecisionOn` is antitone in the class predicate. -/
theorem skolemPositivity_positivityDecisionOn_anti
    {P P' : (s : ℕ) → (Fin s → ℂ) → (Fin s → Polynomial ℂ) → Prop}
    (hPP : ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ), P s β Q → P' s β Q) :
    PositivityDecisionOn P' → PositivityDecisionOn P := by
  rintro ⟨f, hf, h⟩
  exact ⟨f, hf, fun a init hrec hcls => h a init hrec (sp_classesSatisfy_mono hPP hcls)⟩

/-- `UltimatePositivityDecisionOn` is antitone in the class predicate. -/
theorem skolemPositivity_ultimatePositivityDecisionOn_anti
    {P P' : (s : ℕ) → (Fin s → ℂ) → (Fin s → Polynomial ℂ) → Prop}
    (hPP : ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ), P s β Q → P' s β Q) :
    UltimatePositivityDecisionOn P' → UltimatePositivityDecisionOn P := by
  rintro ⟨f, hf, h⟩
  exact ⟨f, hf, fun a init hrec hcls => h a init hrec (sp_classesSatisfy_mono hPP hcls)⟩

/-- `ClassDichotomyEffective` is antitone in the class predicate. -/
theorem skolemPositivity_classDichotomyEffective_anti
    {P P' : (s : ℕ) → (Fin s → ℂ) → (Fin s → Polynomial ℂ) → Prop}
    (hPP : ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ), P s β Q → P' s β Q) :
    ClassDichotomyEffective P' → ClassDichotomyEffective P := by
  rintro ⟨N, N', hN, hN', h⟩
  exact ⟨N, N', hN, hN', fun k H a u hrec r hr s β Q hform hs hP =>
    h k H a u hrec r hr s β Q hform hs (hPP s β Q hP)⟩

/-- Internal collapse: `PositivityTame → PositivityStableOrOscillating`. -/
theorem skolemPositivity_tame_implies_stableOrOscillating :
    PositivityTame → PositivityStableOrOscillating := by
  rintro ⟨h1, h2, h3⟩
  have hPP : ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ),
      (IsStableClass β Q ∨ IsOscillatingClass β Q) → IsTameClass β Q := by
    intro s β Q h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  exact ⟨skolemPositivity_classDichotomyEffective_anti hPP h1,
    skolemPositivity_positivityDecisionOn_anti hPP h2,
    skolemPositivity_ultimatePositivityDecisionOn_anti hPP h3⟩

/-- Internal collapse: `simpleListDominant ∧ PositivitySimpleDominant` give both simple-list
decision conjuncts. -/
theorem skolemPositivity_simple_of_simpleDominant :
    simpleListDominant → PositivitySimpleDominant → positivitySimple ∧ ultimatePositivitySimple := by
  rintro hS ⟨⟨f, hf, h⟩, ⟨g, hg, h'⟩⟩
  exact ⟨⟨f, hf, fun a init hsimple => h a init (hS a init hsimple).1 (hS a init hsimple).2⟩,
    ⟨g, hg, fun a init hsimple => h' a init (hS a init hsimple).1 (hS a init hsimple).2⟩⟩

/-- `SkolemPositivity.Statement` is equivalent to seven of its ten conjuncts. -/
theorem skolemPositivity_statement_iff_core :
    SkolemPositivity.Statement ↔
      (ClassFormExists ∧ ClassFormCount ∧ SignThresholdEffective ∧ PositivityTame ∧
        PositivitySimpleDominant ∧ PositivityOrderFive ∧ simpleListDominant) := by
  constructor
  · rintro ⟨h1, h2, h3, -, h5, h6, h7, h8, -, -⟩
    exact ⟨h1, h2, h3, h5, h6, h7, h8⟩
  · rintro ⟨h1, h2, h3, h5, h6, h7, h8⟩
    obtain ⟨h9, h10⟩ := skolemPositivity_simple_of_simpleDominant h8 h6
    exact ⟨h1, h2, h3, skolemPositivity_tame_implies_stableOrOscillating h5, h5, h6, h7, h8,
      h9, h10⟩


end SkolemPositivityCollapse

section TorsionCMField

open TorsionConjecture TorsionConjecture.AbelianSetting TorsionConjecture.TorsionPoints NumberField


/-- Unconditional conjunct: the second conjunct of `TorsionConjecture.Statement`. -/
theorem torsion_cmFieldProperties : TorsionConjecture.TorsionPoints.CMFieldProperties := by
  refine ⟨?_, ?_⟩
  · intro ζ hζ
    obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_iff_pow_eq_one).mp hζ
    refine ⟨ζ⁻¹, fun e => ?_⟩
    have h1 : (e ζ) ^ n = 1 := by rw [← map_pow, hpow, map_one]
    have h2 : ‖e ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 hn.ne'
    rw [map_inv₀, Complex.inv_eq_conj h2]
  · intro F _ hF x hx
    rcases hF with hreal | hcm
    · refine ⟨x, fun e => ?_⟩
      have h := IsTotallyReal.complexEmbedding_isReal (K := F) (e.comp (algebraMap F Algebraic))
      have h' := ComplexEmbedding.conjugate_coe_eq (e.comp (algebraMap F Algebraic)) ⟨x, hx⟩
      rw [ComplexEmbedding.isReal_iff.mp h] at h'
      exact h'
    · have := hcm
      refine ⟨((IsCMField.complexConj F ⟨x, hx⟩ : F) : Algebraic), fun e => ?_⟩
      exact IsCMField.complexEmbedding_complexConj F (e.comp (algebraMap F Algebraic)) ⟨x, hx⟩

/-- `TorsionConjecture.Statement` is equivalent to its first conjunct. -/
theorem torsion_statement_iff : TorsionConjecture.Statement ↔ TorsionConjecture.Torsion :=
  ⟨fun h => h.1, fun h => ⟨h, torsion_cmFieldProperties⟩⟩

end TorsionCMField

section VojtaCollapse

open VojtaConjecture VojtaConjecture.Arithmetic.TowerBounds
  VojtaConjecture.Arithmetic.CompleteVarieties
  VojtaConjecture.Arithmetic.CompleteVarieties.Variety
  VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm Module NumberField TopologicalSpace

/-- The explicit Vojta inequality (for any gauge functions `G`, `T`) formally implies the
qualitative two-regime statement `VojtaBothDegrees`. -/
theorem vojta_bothDegrees_of_explicitWith {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    (h : VojtaExplicitWith G T) : VojtaBothDegrees := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨⟨g, ⟨Δ⟩⟩, h2⟩ := h k V K D A hK hD hA
  obtain ⟨hcl, h3⟩ := h2 g Δ
  have hsub : ∀ e, K.support ∪ D.support ∪ A.support ⊆ Δ.exceptional e :=
    fun e => Set.subset_union_left
  refine ⟨fun r => ?_, ?_⟩
  · refine ⟨⟨Δ.exceptional (max (G g) (T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊)), (hcl _).1⟩, ?_, hsub _, ?_⟩
    · intro hZ
      exact (hcl _).2 (congrArg (fun Z : Closeds V.X => (Z : Set V.X)) hZ)
    · intro S lK lD lA hWK hWD hWA
      obtain ⟨N, hmod⟩ := (h3 ε hε lK lD lA).1 hWK hWD hWA
      refine ⟨(T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊ : ℕ) + weilTerm S ε N, ?_⟩
      intro F _ _ _ hF P hP
      exact ((h3 ε hε lK lD lA).2 N hmod S F P _ hP).1 r hF rfl
  · refine ⟨⟨Δ.exceptional (max (G g) (T g ⌊ε⁻¹⌋₊)), (hcl _).1⟩, T g ⌊ε⁻¹⌋₊, ?_, hsub _, ?_⟩
    · intro hZ
      exact (hcl _).2 (congrArg (fun Z : Closeds V.X => (Z : Set V.X)) hZ)
    · intro S lK lD lA hWK hWD hWA
      obtain ⟨N, hmod⟩ := (h3 ε hε lK lD lA).1 hWK hWD hWA
      refine ⟨2 ^ (T g ⌊ε⁻¹⌋₊) * ((T g ⌊ε⁻¹⌋₊ : ℕ) + weilTerm S ε N), ?_⟩
      intro F _ _ _ P hP
      exact ((h3 ε hε lK lD lA).2 N hmod S F P _ hP).2 rfl

/-- The second conjunct of `VojtaConjecture.Statement` is implied by the first. -/
theorem vojta_bothDegrees_of_explicit (h : vojtaExplicit) : vojtaBothDegrees :=
  vojta_bothDegrees_of_explicitWith h

/-- `VojtaConjecture.Statement` is equivalent to its first conjunct. -/
theorem vojta_statement_iff_explicit : VojtaConjecture.Statement ↔ vojtaExplicit :=
  ⟨fun h => h.1, fun h => ⟨h, vojta_bothDegrees_of_explicit h⟩⟩

end VojtaCollapse

section ZilberPinkCollapse

open ZilberPinkConjecture

private theorem zp_natAbs_le_sum {n : ℕ} (c : Fin n → Matrix (Fin n) (Fin n) ℤ) (i j k : Fin n) :
    (c i j k).natAbs ≤ ∑ i', ∑ j', ∑ k', (c i' j' k').natAbs :=
  calc (c i j k).natAbs ≤ ∑ k', (c i j k').natAbs :=
        Finset.single_le_sum (f := fun k' => (c i j k').natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
    _ ≤ ∑ j', ∑ k', (c i j' k').natAbs :=
        Finset.single_le_sum (f := fun j' => ∑ k', (c i j' k').natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ∑ k', (c i' j' k').natAbs :=
        Finset.single_le_sum (f := fun i' => ∑ j', ∑ k', (c i' j' k').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem zp_abs_le_of_natAbs_le {z : ℤ} {s : ℕ} (h : z.natAbs ≤ s) : |z| ≤ (s : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

/-- Every arithmetic subgroup of a pure datum satisfies the size hypotheses of the effective
bound for some scale `s ≥ 3`. -/
theorem zilberPink_pure_small_index {n : ℕ} (L : PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (hA : PureShimura.Arithmetic L J₀ Γ) :
    ∃ s, 3 ≤ s ∧ PureShimuraBounds.Small L s ∧ PureShimuraBounds.Index L J₀ Γ s := by
  obtain ⟨hΓ, T, hTfin, hT⟩ := hA
  obtain ⟨s, hs⟩ : ∃ s, s = 3 + n + hTfin.toFinset.card + ∑ i, ∑ j, ∑ k, (L.c i j k).natAbs :=
    ⟨_, rfl⟩
  refine ⟨s, by omega, ⟨by omega, fun i j k => ?_⟩, hΓ, hTfin.toFinset, by omega, fun γ hγ => ?_⟩
  · have := zp_natAbs_le_sum L.c i j k
    exact zp_abs_le_of_natAbs_le (by omega)
  · obtain ⟨t, ht, h⟩ := hT γ hγ
    exact ⟨t, hTfin.mem_toFinset.mpr ht, h⟩

/-- The effective bound for pure data implies the finiteness-of-optimal-subvarieties clause of
`PureShimura.ZilberPink`. -/
theorem zilberPink_pure_optFinite_of_effectiveBound (hE : PureShimuraBounds.EffectiveBound)
    {n : ℕ} (L : PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
    (hJ : J₀ ∈ PureShimura.periodPoints L) (hA : PureShimura.Arithmetic L J₀ Γ)
    (V : Set (Fin n → ℝ)) (hV : PureShimura.Subvariety L J₀ Γ V) :
    {W | PureShimura.Optimal L J₀ Γ V W}.Finite := by
  obtain ⟨s, -, hS, hI⟩ := zilberPink_pure_small_index L J₀ Γ hA
  obtain ⟨⟨δ, hδ⟩, h2⟩ := hE n L J₀ Γ s hJ hS hI V hV.1
  exact (h2 δ hδ).1

private def zp_hgt {n : ℕ} (x : Fin n → ℚ) : ℕ := ∑ i, ((x i).num.natAbs + (x i).den)

private theorem zp_heightAtMost_of_hgt_le {n : ℕ} {x : Fin n → ℚ} {s : ℕ} (h : zp_hgt x ≤ s) :
    MixedShimuraBounds.HeightAtMost s x := by
  intro i
  have h1 : (x i).num.natAbs + (x i).den ≤ zp_hgt x :=
    Finset.single_le_sum (f := fun i => (x i).num.natAbs + (x i).den) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  constructor <;> omega

/-- Every arithmetic subgroup of a mixed datum satisfies the size hypotheses of the effective
bound for some scale `s`. -/
theorem zilberPink_mixed_small_index {n : ℕ} (D : MixedShimura.Datum n) (μ₀ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (hA : MixedShimura.Arithmetic D μ₀ Γ) :
    ∃ s, MixedShimuraBounds.Small D s ∧ MixedShimuraBounds.Index D μ₀ Γ s := by
  obtain ⟨hΓ, T, hTfin, hT⟩ := hA
  obtain ⟨B, hB⟩ := (IsNoetherian.noetherian D.u : D.u.FG)
  obtain ⟨s, hs⟩ : ∃ s, s = n + hTfin.toFinset.card + (∑ i, ∑ j, ∑ k, (D.L.c i j k).natAbs) +
      zp_hgt D.w + ∑ x ∈ B, zp_hgt x := ⟨_, rfl⟩
  refine ⟨s, ⟨by omega, fun i j k => ?_, zp_heightAtMost_of_hgt_le (by omega), ?_⟩, hΓ,
    hTfin.toFinset, by omega, fun γ hγ => ?_⟩
  · have := zp_natAbs_le_sum D.L.c i j k
    exact zp_abs_le_of_natAbs_le (by omega)
  · have hsub : (B : Set (Fin n → ℚ)) ⊆ {x | x ∈ D.u ∧ MixedShimuraBounds.HeightAtMost s x} := by
      intro x hx
      refine ⟨hB ▸ Submodule.subset_span hx, zp_heightAtMost_of_hgt_le ?_⟩
      have := Finset.single_le_sum (f := zp_hgt) (fun _ _ => Nat.zero_le _) (Finset.mem_coe.mp hx)
      omega
    calc D.u = Submodule.span ℚ (B : Set (Fin n → ℚ)) := hB.symm
      _ ≤ Submodule.span ℚ {x | x ∈ D.u ∧ MixedShimuraBounds.HeightAtMost s x} :=
        Submodule.span_mono hsub
  · obtain ⟨t, ht, h⟩ := hT γ hγ
    exact ⟨t, hTfin.mem_toFinset.mpr ht, h⟩

/-- The effective bound for mixed data implies the `OptFinite` clause of
`MixedShimura.ZilberPink`. -/
theorem zilberPink_mixed_optFinite_of_effectiveBound (hE : MixedShimuraBounds.EffectiveBound)
    {n : ℕ} (D : MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))
    (hμ : μ₀ ∈ MixedShimura.periodPoints D) (hA : MixedShimura.Arithmetic D μ₀ Γ) :
    OptimalSubvarieties.OptFinite (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ)
      (MixedShimura.Special D μ₀ Γ) := by
  obtain ⟨s, hS, hI⟩ := zilberPink_mixed_small_index D μ₀ Γ hA
  intro V hV
  obtain ⟨⟨δ, hδ⟩, h2⟩ := hE n D μ₀ Γ s hμ hS hI V hV.1
  exact (h2 δ hδ).1

/-- `ZilberPinkConjecture.Statement` follows from its two effective bounds together with the
well-definedness and atypical-finiteness clauses: both `OptFinite` clauses are redundant. -/
theorem zilberPink_statement_of_core
    (hP : ∀ (n : ℕ) (L : PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
      J₀ ∈ PureShimura.periodPoints L → PureShimura.Arithmetic L J₀ Γ →
        PureShimura.WellDefined L J₀ Γ ∧ PureShimura.AtypFinite L J₀ Γ)
    (hM : ∀ (n : ℕ) (D : MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)),
      μ₀ ∈ MixedShimura.periodPoints D → MixedShimura.Arithmetic D μ₀ Γ →
        OptimalSubvarieties.OptFinite (MixedShimura.hermitianDomain D μ₀)
          (MixedShimura.forms D μ₀ Γ) (MixedShimura.Special D μ₀ Γ) →
        OptimalSubvarieties.ZilberPinkHolds (MixedShimura.hermitianDomain D μ₀)
          (MixedShimura.forms D μ₀ Γ) (MixedShimura.Special D μ₀ Γ)
          (MixedShimura.OrbitEquivalent D Γ)
          (MixedShimura.complexDimension D μ₀ - Module.finrank ℚ D.u))
    (hEP : PureShimuraBounds.EffectiveBound) (hEM : MixedShimuraBounds.EffectiveBound) :
    ZilberPinkConjecture.Statement :=
  ⟨fun n L J₀ Γ hJ hA =>
      ⟨(hP n L J₀ Γ hJ hA).1,
        fun V hV => zilberPink_pure_optFinite_of_effectiveBound hEP L J₀ Γ hJ hA V hV,
        (hP n L J₀ Γ hJ hA).2⟩,
    fun n D μ₀ Γ hμ hA =>
      hM n D μ₀ Γ hμ hA (zilberPink_mixed_optFinite_of_effectiveBound hEM D μ₀ Γ hμ hA),
    hEP, hEM⟩

end ZilberPinkCollapse

section ZilberPinkHeightsArrow

/-- Inside `ZilberPinkHeights`: `ModelHeights` implies finiteness of optimal subvarieties for
every closed set, at every admissible scale `s ≥ 3`. -/
theorem zilberPinkHeights_optFinite_of_modelHeights
    (h : ZilberPinkHeights.PureShimuraBounds.ModelHeights) {n : ℕ}
    (L : ZilberPinkHeights.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ)
    (hJ : J₀ ∈ ZilberPinkHeights.PureShimura.periodPoints L)
    (hS : ZilberPinkHeights.PureShimuraBounds.Small L s) (hs : 3 ≤ s)
    (hI : ZilberPinkHeights.PureShimuraBounds.Index L J₀ Γ s)
    (V : Set (Fin n → ℝ)) (hV : ZilberPinkHeights.PureShimura.Closed L J₀ Γ V) :
    {W | ZilberPinkHeights.PureShimura.Optimal L J₀ Γ V W}.Finite := by
  obtain ⟨r, θ, ζ, -, hMB, -⟩ := h n L J₀ 3 s hJ hS (by norm_num) (dvd_refl 3) hs Γ hI
  obtain ⟨⟨δ, D, K, hFG, hζ, hcut⟩, h2⟩ := hMB V hV
  exact (h2 δ D 1 K one_pos hFG hζ hcut).1

private def zp_toHeights {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n) :
    ZilberPinkHeights.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩

private theorem zp_isForm_iff {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (k : ℕ)
    (f : ZilberPinkConjecture.PureShimura.FrameMatrix L J₀ → ℂ) :
    ZilberPinkConjecture.PureShimura.IsForm L J₀ Γ k f ↔
      ZilberPinkHeights.PureShimura.IsForm (zp_toHeights L) J₀ Γ k f :=
  ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

private theorem zp_closed_iff {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.Closed L J₀ Γ W ↔
      ZilberPinkHeights.PureShimura.Closed (zp_toHeights L) J₀ Γ W :=
  ⟨fun ⟨T, hT, hW⟩ =>
      ⟨T, fun f hf => (hT f hf).imp fun k hk => (zp_isForm_iff L J₀ Γ k f).1 hk, hW⟩,
    fun ⟨T, hT, hW⟩ =>
      ⟨T, fun f hf => (hT f hf).imp fun k hk => (zp_isForm_iff L J₀ Γ k f).2 hk, hW⟩⟩

private theorem zp_subvariety_iff {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ W ↔
      ZilberPinkHeights.PureShimura.Subvariety (zp_toHeights L) J₀ Γ W :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨(zp_closed_iff L J₀ Γ W).1 h1, h2, fun A B hA hB =>
      h3 A B ((zp_closed_iff L J₀ Γ A).2 hA) ((zp_closed_iff L J₀ Γ B).2 hB)⟩,
    fun ⟨h1, h2, h3⟩ => ⟨(zp_closed_iff L J₀ Γ W).2 h1, h2, fun A B hA hB =>
      h3 A B ((zp_closed_iff L J₀ Γ A).1 hA) ((zp_closed_iff L J₀ Γ B).1 hB)⟩⟩

private theorem zp_krullDimension_eq {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.krullDimension L J₀ Γ W =
      ZilberPinkHeights.PureShimura.krullDimension (zp_toHeights L) J₀ Γ W := by
  have hch : ZilberPinkConjecture.PureShimura.chains L J₀ Γ W =
      ZilberPinkHeights.PureShimura.chains (zp_toHeights L) J₀ Γ W := by
    ext m
    constructor
    · rintro ⟨c, hc, h⟩
      exact ⟨c, hc, fun i => ⟨(zp_subvariety_iff L J₀ Γ (c i)).1 (h i).1, (h i).2⟩⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨c, hc, fun i => ⟨(zp_subvariety_iff L J₀ Γ (c i)).2 (h i).1, (h i).2⟩⟩
  unfold ZilberPinkConjecture.PureShimura.krullDimension
    ZilberPinkHeights.PureShimura.krullDimension
  rw [hch]

private theorem zp_defect_eq {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.defect L J₀ Γ W =
      ZilberPinkHeights.PureShimura.defect (zp_toHeights L) J₀ Γ W := by
  have hset : {m | ∃ S, ZilberPinkConjecture.PureShimura.Special L J₀ Γ S ∧ W ⊆ S ∧
        ZilberPinkConjecture.PureShimura.krullDimension L J₀ Γ S = m} =
      {m | ∃ S, ZilberPinkHeights.PureShimura.Special (zp_toHeights L) J₀ Γ S ∧ W ⊆ S ∧
        ZilberPinkHeights.PureShimura.krullDimension (zp_toHeights L) J₀ Γ S = m} := by
    ext m
    constructor
    · rintro ⟨S, hS, hWS, hk⟩
      exact ⟨S, hS, hWS, by rw [← zp_krullDimension_eq]; exact hk⟩
    · rintro ⟨S, hS, hWS, hk⟩
      exact ⟨S, hS, hWS, by rw [zp_krullDimension_eq]; exact hk⟩
  unfold ZilberPinkConjecture.PureShimura.defect ZilberPinkHeights.PureShimura.defect
  rw [hset, zp_krullDimension_eq]

private theorem zp_optimal_iff {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (V W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W ↔
      ZilberPinkHeights.PureShimura.Optimal (zp_toHeights L) J₀ Γ V W :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨(zp_subvariety_iff L J₀ Γ W).1 h1, h2, fun W' hW' hlt hsub => by
      rw [← zp_defect_eq, ← zp_defect_eq]
      exact h3 W' ((zp_subvariety_iff L J₀ Γ W').2 hW') hlt hsub⟩,
    fun ⟨h1, h2, h3⟩ => ⟨(zp_subvariety_iff L J₀ Γ W).2 h1, h2, fun W' hW' hlt hsub => by
      rw [zp_defect_eq, zp_defect_eq]
      exact h3 W' ((zp_subvariety_iff L J₀ Γ W').1 hW') hlt hsub⟩⟩

/-- Cross-archive arrow: `ZilberPinkHeights` (its `ModelHeights` conjunct) implies the
finiteness-of-optimal-subvarieties clause of `ZilberPinkConjecture.PureShimura.ZilberPink`. -/
theorem zilberPinkHeights_modelHeights_implies_conjecture_optFinite
    (h : ZilberPinkHeights.PureShimuraBounds.ModelHeights) {n : ℕ}
    (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ))
    (hJ : J₀ ∈ ZilberPinkConjecture.PureShimura.periodPoints L)
    (hA : ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ)
    (V : Set (Fin n → ℝ)) (hV : ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ V) :
    {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite := by
  obtain ⟨s, hs, hS, hI⟩ := zilberPink_pure_small_index L J₀ Γ hA
  have hfin := zilberPinkHeights_optFinite_of_modelHeights h (zp_toHeights L) J₀ Γ s hJ hS hs hI V
    ((zp_closed_iff L J₀ Γ V).1 hV.1)
  exact hfin.subset fun W hW => (zp_optimal_iff L J₀ Γ V W).1 hW

/-- Statement-level form of the cross-archive arrow. -/
theorem zilberPinkHeights_statement_implies_conjecture_optFinite
    (h : ZilberPinkHeights.Statement) {n : ℕ}
    (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ))
    (hJ : J₀ ∈ ZilberPinkConjecture.PureShimura.periodPoints L)
    (hA : ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ)
    (V : Set (Fin n → ℝ)) (hV : ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ V) :
    {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite :=
  zilberPinkHeights_modelHeights_implies_conjecture_optFinite h.1 L J₀ Γ hJ hA V hV

end ZilberPinkHeightsArrow

section LangSilvermanCollapse

open LangSilvermanConjecture LangSilvermanConjecture.CanonicalHeights
  LangSilvermanConjecture.CanonicalHeights.PolynomialBounds
  LangSilvermanConjecture.Arithmetic.AbelianHeights

/-- `Generates` is monotone in the generating set. -/
theorem langSilverman_generates_mono {K : Ground} {A : AbelianVariety K}
    {S S' : Set (RationalPoint A)} (h : S ⊆ S') (hS : Generates S) : Generates S' := by
  obtain ⟨n, hn, hO⟩ := hS
  refine ⟨n, hn, fun O hne => ?_⟩
  obtain ⟨Q, hQ, hmem⟩ := hO O hne
  have hmono : module S ≤ module S' := AddSubgroup.closure_mono (by
    rintro Q ⟨P, hP, f, hf, rfl⟩
    exact ⟨P, h hP, f, hf, rfl⟩)
  exact ⟨Q, hmono hQ, hmem⟩

/-- The single-point clause of `OverGround` follows from its bounded-height clause: `OverGround`
is implied by its second and third clauses alone. -/
theorem langSilverman_overGround_of_core
    (h : ForAllData fun {_ _ A _} c B => A.dim ≠ 0 →
      (∀ t, Generates {P | c.canon P ≤ t} → Over A (B * t)) ∧
      ∀ (r : ℕ) (P : Fin r → RationalPoint A), LinearIndependent ℤ P →
        Generates (Set.range P) → Over A ((B * r) ^ r * c.reg P)) : OverGround := by
  intro K _ A m c hdim
  obtain ⟨h2, h3⟩ := h K A m c hdim
  refine ⟨fun P hP => h2 (c.canon P) (langSilverman_generates_mono ?_ hP), h2, h3⟩
  intro Q hQ
  rw [Set.mem_singleton_iff] at hQ
  rw [hQ]
  exact (le_refl (c.canon P) : c.canon P ≤ c.canon P)

/-- `OverGround` is equivalent to the conjunction of its second and third clauses. -/
theorem langSilverman_overGround_iff_core :
    OverGround ↔ ForAllData fun {_ _ A _} c B => A.dim ≠ 0 →
      (∀ t, Generates {P | c.canon P ≤ t} → Over A (B * t)) ∧
      ∀ (r : ℕ) (P : Fin r → RationalPoint A), LinearIndependent ℤ P →
        Generates (Set.range P) → Over A ((B * r) ^ r * c.reg P) :=
  ⟨fun h K _ A m c hdim => (h K A m c hdim).2, langSilverman_overGround_of_core⟩

/-- `LangSilvermanConjecture.Statement` with the redundant clause of `OverGround` removed. -/
theorem langSilverman_statement_iff_core :
    LangSilvermanConjecture.Statement ↔
      (LangSilverman ∧
        (ForAllData fun {_ _ A _} c B => A.dim ≠ 0 →
          (∀ t, Generates {P | c.canon P ≤ t} → Over A (B * t)) ∧
          ∀ (r : ℕ) (P : Fin r → RationalPoint A), LinearIndependent ℤ P →
            Generates (Set.range P) → Over A ((B * r) ^ r * c.reg P)) ∧
        HeightGap) :=
  ⟨fun h => ⟨h.1, langSilverman_overGround_iff_core.mp h.2.1, h.2.2⟩,
    fun h => ⟨h.1, langSilverman_overGround_iff_core.mpr h.2.1, h.2.2⟩⟩

end LangSilvermanCollapse

section SkolemProblemCollapse

open SkolemProblem SkolemProblem.Arithmetic.Roth.Subspace

/-- Internal collapse: the computable zero-set description decides whether a zero exists
(every listed progression `(a, L)` contains its own starting index `a`). -/
theorem skolemProblem_decidable_of_zeroSet (h : SkolemZeroSet) : SkolemDecidable := by
  obtain ⟨Z, hZ, hz⟩ := h
  have key : ∀ p : List ℤ × List ℤ,
      (∃ k, recSeqList p.1 p.2 k = 0) ↔ 0 < (Z p).1.length + (Z p).2.length := by
    intro p
    constructor
    · rintro ⟨k, hk⟩
      rcases (hz p k).mp hk with hmem | ⟨pr, hpr, -, -⟩
      · have := List.length_pos_of_mem hmem
        omega
      · have := List.length_pos_of_mem hpr
        omega
    · intro hpos
      by_cases h1 : 0 < (Z p).1.length
      · obtain ⟨k, hk⟩ := List.exists_mem_of_length_pos h1
        exact ⟨k, (hz p k).mpr (Or.inl hk)⟩
      · have h2 : 0 < (Z p).2.length := by omega
        obtain ⟨pr, hpr⟩ := List.exists_mem_of_length_pos h2
        exact ⟨pr.1, (hz p pr.1).mpr (Or.inr ⟨pr, hpr, le_refl _, rfl⟩)⟩
  have hpred : PrimrecPred (fun q : List ℕ × List (ℕ × ℕ) => 0 < q.1.length + q.2.length) :=
    Primrec.nat_lt.comp (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd))
  have hprim : Primrec (fun q : List ℕ × List (ℕ × ℕ) => decide (0 < q.1.length + q.2.length)) :=
    hpred.decide
  refine ComputablePred.computable_iff.mpr
    ⟨fun p => decide (0 < (Z p).1.length + (Z p).2.length), hprim.to_comp.comp hZ, ?_⟩
  funext p
  apply propext
  rw [key p]
  simp

/-- `SkolemProblem.Statement` is equivalent to six of its seven conjuncts. -/
theorem skolemProblem_statement_iff_core :
    SkolemProblem.Statement ↔
      (SkolemZeroSet ∧ skolemBound_explicit ∧ computable_skolemExplicit ∧ positivityDecision ∧
        skolemZerosPeriodic_explicit ∧ positivity_explicit) :=
  ⟨fun h => h.2, fun h => ⟨skolemProblem_decidable_of_zeroSet h.1, h⟩⟩

end SkolemProblemCollapse

section BMYCollapse

open BogomolovMiyaokaYau BogomolovMiyaokaYau.Arithmetic
  BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain IsLocalRing
open BogomolovMiyaokaYau.Arithmetic.SmoothCurve

private theorem bmy_rho_le {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (_hs : 0 ≤ s) : rho g s ≤ 3 * s := by
  have hg' : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  unfold rho
  split_ifs with h
  · exact le_rfl
  · have h1 : (g : ℝ) - 1 < 3 * s := not_le.mp h
    have h3s : 0 < 3 * s := by linarith
    have hkey : 2 * (g : ℝ) - 2 - 3 * s ≤ ((g : ℝ) - 1) ^ 2 / (3 * s) := by
      rw [le_div_iff₀ h3s]
      nlinarith [sq_nonneg (3 * s - ((g : ℝ) - 1))]
    linarith

private theorem bmy_rho_nonneg {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ rho g s := by
  have hg' : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  unfold rho
  split_ifs with h
  · linarith
  · have h1 : (g : ℝ) - 1 < 3 * s := not_le.mp h
    have h3s : 0 < 3 * s := by linarith
    have hkey : ((g : ℝ) - 1) ^ 2 / (3 * s) ≤ (g : ℝ) - 1 := by
      rw [div_le_iff₀ h3s]
      nlinarith
    linarith

private theorem bmy_inv_le_one (m : ℕ) : (1 / (m : ℝ)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    rw [div_le_one (by linarith)]
    exact hm

private theorem bmy_tau_le_two {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (l : HeightOneSpectrum (𝓞 F)) (hg : 2 ≤ C.genus) : tau C l ≤ 2 * (C.genus : ℝ) - 2 := by
  unfold tau
  refine csInf_le ⟨0, ?_⟩ (Set.mem_insert _ _)
  rintro r (rfl | ⟨𝒳, f, i, -, rfl⟩)
  · have : (2 : ℝ) ≤ (C.genus : ℝ) := by exact_mod_cast hg
    linarith
  · exact bmy_rho_nonneg hg (finsum_nonneg fun q => by positivity)

private theorem bmy_tau_le_three_nu {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (l : HeightOneSpectrum (𝓞 F)) (hg : 2 ≤ C.genus) {n : ℕ} (hn : nu C l = (n : ℕ∞)) :
    tau C l ≤ 3 * (n : ℝ) := by
  have hlt : nu C l < (n : ℕ∞) + 1 := by
    rw [hn]
    exact_mod_cast Nat.lt_succ_self n
  unfold nu at hlt
  obtain ⟨𝒳, h1⟩ := iInf_lt_iff.mp hlt
  obtain ⟨f, h2⟩ := iInf_lt_iff.mp h1
  obtain ⟨i, h3⟩ := iInf_lt_iff.mp h2
  obtain ⟨hmodel, h4⟩ := iInf_lt_iff.mp h3
  have hcard : ENat.card (Node f (IsLocalRing.maximalIdeal _)) ≤ (n : ℕ∞) :=
    (ENat.lt_add_one_iff (ENat.natCast_ne_top n)).mp h4
  have hfin : Finite (Node f (IsLocalRing.maximalIdeal _)) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    rw [ENat.card_eq_top_of_infinite] at hcard
    exact absurd hcard (by simp)
  have := Fintype.ofFinite (Node f (IsLocalRing.maximalIdeal _))
  have hcardNat : Fintype.card (Node f (IsLocalRing.maximalIdeal _)) ≤ n := by
    rw [ENat.card_eq_coe_fintype_card] at hcard
    exact_mod_cast hcard
  have hs_le : (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / (q.1.2 : ℝ))) ≤ (n : ℝ) := by
    rw [finsum_eq_sum_of_fintype]
    calc ∑ q : Node f (IsLocalRing.maximalIdeal _), (1 / (q.1.2 : ℝ))
        ≤ ∑ _q : Node f (IsLocalRing.maximalIdeal _), (1 : ℝ) :=
          Finset.sum_le_sum fun q _ => bmy_inv_le_one q.1.2
      _ = (Fintype.card (Node f (IsLocalRing.maximalIdeal _)) : ℝ) := by simp
      _ ≤ (n : ℝ) := by exact_mod_cast hcardNat
  have hs0 : 0 ≤ ∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / (q.1.2 : ℝ)) :=
    finsum_nonneg fun q => by positivity
  have htau : tau C l ≤
      rho C.genus (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / (q.1.2 : ℝ))) := by
    unfold tau
    refine csInf_le ⟨0, ?_⟩ (Set.mem_insert_of_mem _ ⟨𝒳, f, i, hmodel, rfl⟩)
    rintro r (rfl | ⟨𝒳', f', i', -, rfl⟩)
    · have : (2 : ℝ) ≤ (C.genus : ℝ) := by exact_mod_cast hg
      linarith
    · exact bmy_rho_nonneg hg (finsum_nonneg fun q => by positivity)
  have hrho := bmy_rho_le hg hs0
  linarith

private theorem bmy_tau_le_min {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (l : HeightOneSpectrum (𝓞 F)) {g : ℕ} (hgen : C.genus = g) (hg : 2 ≤ g) (hν : nu C l ≠ 0) :
    tau C l ≤ ((min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat : ℝ) ∧
      (1 : ℝ) ≤ ((min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat : ℝ) := by
  have hg2 : 2 ≤ C.genus := hgen ▸ hg
  have h2 : tau C l ≤ 2 * (g : ℝ) - 2 := by
    have := bmy_tau_le_two C l hg2
    rw [hgen] at this
    exact this
  have hcast : ((2 * g - 2 : ℕ) : ℝ) = 2 * (g : ℝ) - 2 := by
    have h22 : 2 ≤ 2 * g := by omega
    rw [Nat.cast_sub h22]
    push_cast
    ring
  rcases eq_or_ne (nu C l) ⊤ with htop | hne
  · have e : (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat = 2 * g - 2 := by
      rw [htop, ENat.mul_top (by norm_num), min_eq_left le_top, ENat.toNat_natCast]
    rw [e]
    refine ⟨by rw [hcast]; exact h2, ?_⟩
    have : 1 ≤ 2 * g - 2 := by omega
    exact_mod_cast this
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hn' : nu C l = (n : ℕ∞) := hn.symm
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hν (by simpa using hn')
    have h3 := bmy_tau_le_three_nu C l hg2 hn'
    have e : (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat = min (2 * g - 2) (3 * n) := by
      have h3n : (3 : ℕ∞) * (n : ℕ∞) = ((3 * n : ℕ) : ℕ∞) := by push_cast; rfl
      have hmin : min ((2 * g - 2 : ℕ) : ℕ∞) ((3 * n : ℕ) : ℕ∞) =
          ((min (2 * g - 2) (3 * n) : ℕ) : ℕ∞) := by
        rcases le_total (2 * g - 2) (3 * n) with h | h
        · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
        · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]
      rw [hn', h3n, hmin, ENat.toNat_natCast]
    rw [e]
    constructor
    · rw [Nat.cast_min]
      refine le_min (by rw [hcast]; exact h2) ?_
      push_cast
      exact h3
    · have : 1 ≤ min (2 * g - 2) (3 * n) := Nat.le_min.mpr ⟨by omega, by omega⟩
      exact_mod_cast this

/-- **Internal collapse of `BoundsWith`.** For `2 ≤ g` and `0 ≤ ε` the first two inequalities of
`BoundsWith g d ε A` follow from the finiteness clause and the last two (the `tau` forms). -/
theorem bmy_boundsWith_iff_core {g d : ℕ} {ε A : ℝ} (hg : 2 ≤ g) (hε : 0 ≤ ε) :
    BoundsWith g d ε A ↔
      ForCurves fun {F E} _ _ _ _ _ C C' _ f i => finrank ℚ F ≤ d → C.genus = g →
        IsStable C' f i → ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → GlobalSections C' f i 1)
          (ξ₂ : Fin n₂ → GlobalSections C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
          (N : HeightOneSpectrum (𝓞 F) → ℝ), IsFrame C' f i 1 ξ₁ s₁ t₁ → IsFrame C' f i 2 ξ₂ s₂ t₂ →
          κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C' 2 ξ₁ s₁ t₁ / finrank F E →
          δ = nodeSum f / finrank F E →
          Δ = Real.log |(discr F : ℝ)| → (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) →
          {l | nu C l ≠ 0}.Finite ∧
            κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A ∧
            δ ≤ (4 * g + 2 + ε) * Δ +
              ∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A := by
  constructor
  · intro h F E _ _ _ _ _ C C' p 𝒳 f i hp hF hgenus hst n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N hf₁ hf₂ hκ hδ
      hΔ hN
    obtain ⟨hfin, -, -, h3, h4⟩ := h F E C C' p 𝒳 f i hp hF hgenus hst n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N
      hf₁ hf₂ hκ hδ hΔ hN
    exact ⟨hfin, h3, h4⟩
  · intro h F E _ _ _ _ _ C C' p 𝒳 f i hp hF hgenus hst n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N hf₁ hf₂ hκ hδ
      hΔ hN
    obtain ⟨hfin, h3, h4⟩ := h F E C C' p 𝒳 f i hp hF hgenus hst n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N
      hf₁ hf₂ hκ hδ hΔ hN
    have hg' : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have hNnn : ∀ l, 0 ≤ N l := fun l => by
      rw [hN l]
      exact Real.log_natCast_nonneg _
    have e3 : (∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l) =
        ∑ l ∈ hfin.toFinset, (tau C l + ε) * N l :=
      finsum_mem_eq_finite_toFinset_sum (fun l => (tau C l + ε) * N l) hfin
    have e4 : (∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * tau C l + ε) * N l) =
        ∑ l ∈ hfin.toFinset, ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * tau C l + ε) * N l :=
      finsum_mem_eq_finite_toFinset_sum
        (fun l => ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * tau C l + ε) * N l) hfin
    have e2 : (∑ᶠ (l) (_ : nu C l ≠ 0), N l) = ∑ l ∈ hfin.toFinset, N l :=
      finsum_mem_eq_finite_toFinset_sum (fun l => N l) hfin
    have e1 : (∑ᶠ l, ((min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat : ℝ) * N l) =
        ∑ l ∈ hfin.toFinset, ((min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat : ℝ) * N l := by
      apply finsum_eq_sum_of_support_subset
      intro l hl
      rw [Function.mem_support] at hl
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      show nu C l ≠ 0
      intro h0
      apply hl
      rw [h0]
      simp
    refine ⟨hfin, ?_, ?_, h3, h4⟩
    · have hterm : ∀ l ∈ hfin.toFinset, (tau C l + ε) * N l ≤
          (1 + ε) * (((min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat : ℝ) * N l) := by
        intro l hl
        have hν : nu C l ≠ 0 := (Set.Finite.mem_toFinset hfin).mp hl
        obtain ⟨ha, hb⟩ := bmy_tau_le_min C l hgenus hg hν
        have key : tau C l + ε ≤
            (1 + ε) * ((min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat : ℝ) := by
          nlinarith [mul_nonneg hε (sub_nonneg.mpr hb)]
        calc (tau C l + ε) * N l
            ≤ ((1 + ε) * ((min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat : ℝ)) * N l :=
              mul_le_mul_of_nonneg_right key (hNnn l)
          _ = (1 + ε) * (((min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat : ℝ) * N l) := by ring
      have hsum := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at hsum
      rw [e1]
      rw [e3] at h3
      linarith
    · have hpos : (0 : ℝ) < (g : ℝ) - 1 := by linarith
      have hterm : ∀ l ∈ hfin.toFinset,
          ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * tau C l + ε) * N l ≤ (4 * (g : ℝ) + 2 + ε) * N l := by
        intro l hl
        have hν : nu C l ≠ 0 := (Set.Finite.mem_toFinset hfin).mp hl
        have h2 : tau C l ≤ 2 * (g : ℝ) - 2 := by
          have := bmy_tau_le_two C l (hgenus ▸ hg)
          rw [hgenus] at this
          exact this
        have hcoef : 0 ≤ (2 * (g : ℝ) + 1) / ((g : ℝ) - 1) := div_nonneg (by linarith) hpos.le
        have h5 : (2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * tau C l ≤
            (2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * (2 * (g : ℝ) - 2) :=
          mul_le_mul_of_nonneg_left h2 hcoef
        have h6 : (2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * (2 * (g : ℝ) - 2) = 4 * (g : ℝ) + 2 := by
          field_simp
          ring
        exact mul_le_mul_of_nonneg_right (by linarith) (hNnn l)
      have hsum := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at hsum
      rw [e2]
      rw [e4] at h4
      nlinarith [hsum]

end BMYCollapse

section UniformMordellCountRange

open UniformMordellCountSharp UniformMordellCountSharp.Arithmetic

/-- Comparison file `UniformMordellCountSharp`: under `Count`, a curve of genus `g ≥ 2` over a
number field of degree `d` with `g + d + 5 ≤ ack 18 (g + 4)` has at most
`strongBound g = ack 18 (g + 5)` rational points. -/
theorem uniformMordellCountSharp_card_le_strongBound_of_count
    (hC : UniformMordellCountSharp.Count) (F : Type) [Field F] [NumberField F]
    (C : SmoothCurve F) (hg : 2 ≤ C.genus)
    (hd : C.genus + Module.finrank ℚ F + 5 ≤ ack 18 (C.genus + 4)) :
    ENat.card C.Point ≤ (CurveBounds.strongBound C.genus : ℕ) := by
  have h1 : ENat.card C.Point ≤ ((ack 11 (C.genus + Module.finrank ℚ F + 5) : ℕ) : ℕ∞) :=
    hC F C hg
  have h3 : ack 18 (C.genus + 5) = ack 17 (ack 18 (C.genus + 4)) := ack_succ_succ 17 (C.genus + 4)
  have h2 : ack 11 (C.genus + Module.finrank ℚ F + 5) ≤ ack 18 (C.genus + 5) := by
    rw [h3]
    exact (ack_mono_right 11 hd).trans (ack_mono_left _ (by norm_num))
  exact h1.trans (by exact_mod_cast h2)

/-- Hence, given `Count`, the hypothesis `strongBound g < card C.Point` of `Model` is never met
over a field of degree `d` with `g + d + 5 ≤ ack 18 (g + 4)`: in that range `Model` holds
vacuously. -/
theorem uniformMordellCountSharp_model_hypothesis_empty_of_count
    (hC : UniformMordellCountSharp.Count) (F : Type) [Field F] [NumberField F]
    (C : SmoothCurve F) (hg : 2 ≤ C.genus)
    (hd : C.genus + Module.finrank ℚ F + 5 ≤ ack 18 (C.genus + 4)) :
    ¬ ((CurveBounds.strongBound C.genus : ℕ∞) < ENat.card C.Point) :=
  not_lt.mpr (uniformMordellCountSharp_card_le_strongBound_of_count hC F C hg hd)

end UniformMordellCountRange

section ZilberPinkAtypicalCollapse

open ZilberPinkConjecture

/-- Generic form of the collapse.  For a dimension defined by chains of subvarieties, bounded on
the ambient set, with least special sets, finiteness of optimal subvarieties implies the
atypical-intersection finiteness clause: every atypical subvariety lies in an optimal one of
largest dimension among those of no larger defect, and that one is again atypical. -/
private theorem zpa_atypFinite_generic {A : Type} (Sub Spec : Set A → Prop)
    (chains : Set A → Set ℕ) (dim : Set A → ℕ) (defect : Set A → ℤ) (X : Set A) (N : ℕ)
    (hch : ∀ W, chains W =
      {m | ∃ c : Fin (m + 1) → Set A, StrictMono c ∧ ∀ i, Sub (c i) ∧ c i ⊆ W})
    (hdim : ∀ W, dim W = sSup (chains W))
    (hdef : ∀ W, defect W =
      ((sInf {m | ∃ S, Spec S ∧ W ⊆ S ∧ dim S = m} : ℕ) : ℤ) - (dim W : ℤ))
    (hX : ∀ W, Sub W → W ⊆ X)
    (hN : ∀ m ∈ chains X, m ≤ N)
    (hleast : ∀ W, Sub W → ∃ S, IsLeast {S | Spec S ∧ W ⊆ S} S)
    (hopt : ∀ V, Sub V →
      {W | Sub W ∧ W ⊆ V ∧ ∀ W', Sub W' → W ⊂ W' → W' ⊆ V → defect W < defect W'}.Finite)
    (S V : Set A) (hS : Spec S) (hV : Sub V) (hVS : V ⊆ S) :
    ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
      (∀ Q ∈ 𝒬, ∃ T, Spec T ∧ T ⊆ S ∧ Maximal (fun Y => Sub Y ∧ Y ⊆ V ∩ T) Q ∧
        dim V + dim T < dim Q + dim S) ∧
      ∀ W, (∃ T, Spec T ∧ T ⊆ S ∧ Maximal (fun Y => Sub Y ∧ Y ⊆ V ∩ T) W ∧
        dim V + dim T < dim W + dim S) → ∃ Q ∈ 𝒬, W ⊆ Q := by
  have hbdd : ∀ W, BddAbove (chains W) := by
    intro W
    refine ⟨N, fun m hm => hN m ?_⟩
    rw [hch] at hm ⊢
    obtain ⟨c, hc, h⟩ := hm
    exact ⟨c, hc, fun i => ⟨(h i).1, hX _ (h i).1⟩⟩
  have hmono : ∀ {W W' : Set A}, W ⊆ W' → dim W ≤ dim W' := by
    intro W W' h
    rw [hdim, hdim]
    rcases (chains W).eq_empty_or_nonempty with he | hne
    · rw [he]
      simp
    · refine csSup_le_csSup (hbdd W') hne fun m hm => ?_
      rw [hch] at hm ⊢
      obtain ⟨c, hc, h'⟩ := hm
      exact ⟨c, hc, fun i => ⟨(h' i).1, (h' i).2.trans h⟩⟩
  have hstrict : ∀ {W W' : Set A}, Sub W → Sub W' → W ⊂ W' → dim W < dim W' := by
    intro W W' hW hW' hlt
    have hne : (chains W).Nonempty := by
      refine ⟨0, ?_⟩
      rw [hch]
      refine ⟨fun _ => W, fun i j hij => ?_, fun _ => ⟨hW, subset_rfl⟩⟩
      have hi := i.isLt
      have hj := j.isLt
      have hij' : (i : ℕ) < j := hij
      exact absurd hij' (by omega)
    have hmem : sSup (chains W) ∈ chains W := Nat.sSup_mem hne (hbdd W)
    generalize hmdef : sSup (chains W) = m at hmem
    rw [hch] at hmem
    obtain ⟨c, hc, h⟩ := hmem
    have h1 : m + 1 ∈ chains W' := by
      rw [hch]
      refine ⟨fun i : Fin (m + 1 + 1) => if hi : (i : ℕ) < m + 1 then c ⟨i, hi⟩ else W', ?_, ?_⟩
      · intro i j hij
        have hi := i.isLt
        have hj := j.isLt
        have hij' : (i : ℕ) < j := hij
        dsimp only
        split_ifs with h1 h2 h2
        · exact hc hij'
        · exact lt_of_le_of_lt (h _).2 hlt
        · omega
        · omega
      · intro i
        dsimp only
        split_ifs with h1
        · exact ⟨(h _).1, (h _).2.trans hlt.1⟩
        · exact ⟨hW', subset_rfl⟩
    have h2 := le_csSup (hbdd W') h1
    rw [hdim W, hdim W', hmdef]
    omega
  have hdefect : ∀ {W S₀ : Set A}, IsLeast {S | Spec S ∧ W ⊆ S} S₀ →
      defect W = (dim S₀ : ℤ) - (dim W : ℤ) := by
    intro W S₀ h
    have hinf : sInf {m | ∃ S, Spec S ∧ W ⊆ S ∧ dim S = m} = dim S₀ := by
      apply le_antisymm
      · exact Nat.sInf_le ⟨S₀, h.1.1, h.1.2, rfl⟩
      · refine le_csInf ?_ ?_
        · exact ⟨dim S₀, S₀, h.1.1, h.1.2, rfl⟩
        · rintro m ⟨S', hS', hWS', rfl⟩
          exact hmono (h.2 ⟨hS', hWS'⟩)
    rw [hdef, hinf]
  refine ⟨{Q | (Sub Q ∧ Q ⊆ V ∧ ∀ W', Sub W' → Q ⊂ W' → W' ⊆ V → defect Q < defect W') ∧
      ∃ T, Spec T ∧ T ⊆ S ∧ Maximal (fun Y => Sub Y ∧ Y ⊆ V ∩ T) Q ∧
        dim V + dim T < dim Q + dim S},
    (hopt V hV).subset (fun Q hQ => hQ.1), fun Q hQ => hQ.2, ?_⟩
  rintro W ⟨T, hT, hTS, hmax, hineq⟩
  have hWsub : Sub W := hmax.1.1
  have hWV : W ⊆ V := fun x hx => (hmax.1.2 hx).1
  have hWT : W ⊆ T := fun x hx => (hmax.1.2 hx).2
  obtain ⟨Ws, ⟨hWs, hWWs, hWsV, hdWs⟩, hWsmax⟩ : ∃ Ws,
      (Sub Ws ∧ W ⊆ Ws ∧ Ws ⊆ V ∧ defect Ws ≤ defect W) ∧
        ∀ W', (Sub W' ∧ W ⊆ W' ∧ W' ⊆ V ∧ defect W' ≤ defect W) → dim W' ≤ dim Ws := by
    have hKne : {k | ∃ W', (Sub W' ∧ W ⊆ W' ∧ W' ⊆ V ∧ defect W' ≤ defect W) ∧
        dim W' = k}.Nonempty := ⟨dim W, W, ⟨hWsub, subset_rfl, hWV, le_rfl⟩, rfl⟩
    have hKbdd : BddAbove {k | ∃ W', (Sub W' ∧ W ⊆ W' ∧ W' ⊆ V ∧ defect W' ≤ defect W) ∧
        dim W' = k} := by
      refine ⟨dim V, ?_⟩
      rintro k ⟨W', ⟨-, -, h, -⟩, rfl⟩
      exact hmono h
    obtain ⟨Ws, hP, hk⟩ := Nat.sSup_mem hKne hKbdd
    refine ⟨Ws, hP, fun W' hP' => ?_⟩
    rw [hk]
    exact le_csSup hKbdd ⟨W', hP', rfl⟩
  obtain ⟨Ts, hTs⟩ := hleast Ws hWs
  obtain ⟨TW, hTW⟩ := hleast W hWsub
  have hdefWs := hdefect hTs
  have hdefW := hdefect hTW
  have hTWT : dim TW ≤ dim T := hmono (hTW.2 ⟨hT, hWT⟩)
  have hoptWs : ∀ W', Sub W' → Ws ⊂ W' → W' ⊆ V → defect Ws < defect W' := by
    intro W' hW' hlt hW'V
    by_contra hcon
    have h1 : dim W' ≤ dim Ws :=
      hWsmax W' ⟨hW', hWWs.trans hlt.1, hW'V, (not_lt.mp hcon).trans hdWs⟩
    have h2 := hstrict hWs hW' hlt
    omega
  refine ⟨Ws, ⟨⟨hWs, hWsV, hoptWs⟩, Ts, hTs.1.1, hTs.2 ⟨hS, hWsV.trans hVS⟩,
    ⟨⟨hWs, fun x hx => ⟨hWsV hx, hTs.1.2 hx⟩⟩, ?_⟩, ?_⟩, hWWs⟩
  · intro Y hY hWsY
    by_contra hcon
    have hlt : Ws ⊂ Y := ⟨hWsY, hcon⟩
    have h1 := hoptWs Y hY.1 hlt fun x hx => (hY.2 hx).1
    obtain ⟨TY, hTY⟩ := hleast Y hY.1
    have h2 := hdefect hTY
    have h3 : dim TY ≤ dim Ts := hmono (hTY.2 ⟨hTs.1.1, fun x hx => (hY.2 hx).2⟩)
    have h4 := hstrict hWs hY.1 hlt
    omega
  · omega

/-- Pure case: the atypical-intersection clause of `PureShimura.ZilberPink` follows from its
well-definedness clause and its finiteness-of-optimal-subvarieties clause. -/
theorem zilberPink_pure_atypFinite_of_wellDefined_optFinite {n : ℕ}
    (L : PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
    (hW : PureShimura.WellDefined L J₀ Γ)
    (hO : ∀ V, PureShimura.Subvariety L J₀ Γ V → {W | PureShimura.Optimal L J₀ Γ V W}.Finite) :
    PureShimura.AtypFinite L J₀ Γ := fun S V hS hV hVS =>
  zpa_atypFinite_generic (PureShimura.Subvariety L J₀ Γ) (PureShimura.Special L J₀ Γ)
    (PureShimura.chains L J₀ Γ) (PureShimura.krullDimension L J₀ Γ) (PureShimura.defect L J₀ Γ)
    (PureShimura.hermitianDomain L J₀) (PureShimura.complexDimension L J₀)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun W hW' => by
      obtain ⟨⟨T, -, rfl⟩, -⟩ := hW'
      exact fun J hJ => hJ.1)
    (fun _ hm => hW.2.2.1.2 hm) hW.2.2.2 hO S V hS hV hVS

/-- Abstract case, used by the mixed half: in `OptimalSubvarieties`, `AtypFinite` follows from
`OptFinite`, the bound on chains and the existence of least special sets. -/
theorem zilberPink_abstract_atypFinite_of_optFinite {A : Type} (X : Set A) (𝓕 : Set (A → ℂ))
    (SpecialSet : Set A → Prop) (N : ℕ)
    (hN : IsGreatest (OptimalSubvarieties.chains X 𝓕 X) N)
    (hleast : ∀ W, OptimalSubvarieties.Subvariety X 𝓕 W →
      ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S)
    (hO : OptimalSubvarieties.OptFinite X 𝓕 SpecialSet) :
    OptimalSubvarieties.AtypFinite X 𝓕 SpecialSet := fun S V hS hV hVS =>
  zpa_atypFinite_generic (OptimalSubvarieties.Subvariety X 𝓕) SpecialSet
    (OptimalSubvarieties.chains X 𝓕) (OptimalSubvarieties.krullDimension X 𝓕)
    (OptimalSubvarieties.defect X 𝓕 SpecialSet) X N
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun W hW' => by
      obtain ⟨⟨T, -, rfl⟩, -⟩ := hW'
      exact fun p hp => hp.1)
    (fun _ hm => hN.2 hm) hleast hO S V hS hV hVS

/-- `PureShimura.ZilberPink` is equivalent to its well-definedness and optimal-finiteness
clauses. -/
theorem zilberPink_pure_iff_core :
    PureShimura.ZilberPink ↔
      ∀ (n : ℕ) (L : PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
        J₀ ∈ PureShimura.periodPoints L → PureShimura.Arithmetic L J₀ Γ →
          PureShimura.WellDefined L J₀ Γ ∧
            ∀ V, PureShimura.Subvariety L J₀ Γ V →
              {W | PureShimura.Optimal L J₀ Γ V W}.Finite :=
  ⟨fun h n L J₀ Γ hJ hA => ⟨(h n L J₀ Γ hJ hA).1, (h n L J₀ Γ hJ hA).2.1⟩,
    fun h n L J₀ Γ hJ hA => ⟨(h n L J₀ Γ hJ hA).1, (h n L J₀ Γ hJ hA).2,
      zilberPink_pure_atypFinite_of_wellDefined_optFinite L J₀ Γ (h n L J₀ Γ hJ hA).1
        (h n L J₀ Γ hJ hA).2⟩⟩

/-- `ZilberPinkConjecture.Statement` is equivalent to its two effective bounds together with the
well-definedness clauses of the pure and the mixed half.  All four finiteness clauses
(`OptFinite` and `AtypFinite`, pure and mixed) are derived. -/
theorem zilberPink_statement_iff_core :
    ZilberPinkConjecture.Statement ↔
      (∀ (n : ℕ) (L : PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
        J₀ ∈ PureShimura.periodPoints L → PureShimura.Arithmetic L J₀ Γ →
          PureShimura.WellDefined L J₀ Γ) ∧
      (∀ (n : ℕ) (D : MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)),
        μ₀ ∈ MixedShimura.periodPoints D → MixedShimura.Arithmetic D μ₀ Γ →
          (∀ p ∈ MixedShimura.hermitianDomain D μ₀,
            OptimalSubvarieties.Subvariety (MixedShimura.hermitianDomain D μ₀)
              (MixedShimura.forms D μ₀ Γ)
              (OptimalSubvarieties.hull (MixedShimura.OrbitEquivalent D Γ) {p})) ∧
          (∀ W, OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀)
              (MixedShimura.forms D μ₀ Γ) W →
            OptimalSubvarieties.hull (MixedShimura.OrbitEquivalent D Γ) W = W) ∧
          (∀ S, MixedShimura.Special D μ₀ Γ S →
            OptimalSubvarieties.Subvariety (MixedShimura.hermitianDomain D μ₀)
              (MixedShimura.forms D μ₀ Γ) S) ∧
          IsGreatest (OptimalSubvarieties.chains (MixedShimura.hermitianDomain D μ₀)
              (MixedShimura.forms D μ₀ Γ) (MixedShimura.hermitianDomain D μ₀))
            (MixedShimura.complexDimension D μ₀ - Module.finrank ℚ D.u) ∧
          ∀ W, OptimalSubvarieties.Subvariety (MixedShimura.hermitianDomain D μ₀)
              (MixedShimura.forms D μ₀ Γ) W →
            ∃ S, IsLeast {S | MixedShimura.Special D μ₀ Γ S ∧ W ⊆ S} S) ∧
      PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound := by
  constructor
  · rintro ⟨hP, hM, hEP, hEM⟩
    exact ⟨fun n L J₀ Γ hJ hA => (hP n L J₀ Γ hJ hA).1,
      fun n D μ₀ Γ hμ hA => (hM n D μ₀ Γ hμ hA).1, hEP, hEM⟩
  · rintro ⟨hP, hM, hEP, hEM⟩
    refine ⟨fun n L J₀ Γ hJ hA => ?_, fun n D μ₀ Γ hμ hA => ?_, hEP, hEM⟩
    · have hO := fun V hV => zilberPink_pure_optFinite_of_effectiveBound hEP L J₀ Γ hJ hA V hV
      exact ⟨hP n L J₀ Γ hJ hA, hO,
        zilberPink_pure_atypFinite_of_wellDefined_optFinite L J₀ Γ (hP n L J₀ Γ hJ hA) hO⟩
    · have hO := zilberPink_mixed_optFinite_of_effectiveBound hEM D μ₀ Γ hμ hA
      have hF := hM n D μ₀ Γ hμ hA
      exact ⟨hF, hO,
        zilberPink_abstract_atypFinite_of_optFinite _ _ _ _ hF.2.2.2.1 hF.2.2.2.2 hO⟩

/-- Cross-archive arrow: `ZilberPinkHeights.Statement` together with the well-definedness clause
gives all of `ZilberPinkConjecture.PureShimura.ZilberPink`. -/
theorem zilberPinkHeights_statement_implies_pure_zilberPink
    (h : ZilberPinkHeights.Statement)
    (hW : ∀ (n : ℕ) (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
      (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ ZilberPinkConjecture.PureShimura.periodPoints L →
        ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ →
          ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ) :
    ZilberPinkConjecture.PureShimura.ZilberPink := fun n L J₀ Γ hJ hA =>
  have hO := fun V hV =>
    zilberPinkHeights_statement_implies_conjecture_optFinite h L J₀ Γ hJ hA V hV
  ⟨hW n L J₀ Γ hJ hA, hO,
    zilberPink_pure_atypFinite_of_wellDefined_optFinite L J₀ Γ (hW n L J₀ Γ hJ hA) hO⟩

end ZilberPinkAtypicalCollapse

end FableRemainingArchive
