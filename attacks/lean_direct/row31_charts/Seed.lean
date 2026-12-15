import row31_charts.SearchCode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology


variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}

def price (d : Datum) : ℕ := cut d (exponent d)

theorem price_computable : Computable price := cut_comp.comp Computable.id exponent_comp

lemma price_ge (d : Datum) : exponent d ≤ price d := by unfold price cut; omega
lemma price_pos (d : Datum) : 0 < price d := (Nat.succ_pos _).trans_le (price_ge d)

def Small (d : Datum) (m : ℕ) : Prop :=
  price d < m ∧ ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    Presented d β Q ∧ |dominantPart β Q m m| ≤ (dominantModulus β / sep (scale d))^m

lemma same_radius {t : ℕ} {γ : Fin t → ℂ} {R : Fin t → ℂ[X]}
    (h : Presented d β Q) (g : Presented d γ R) : dominantModulus β = dominantModulus γ := by
  obtain ⟨e,he⟩ := same_form h g
  unfold dominantModulus
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rw [(he i).1]
    exact Finset.le_sup (f := fun j => ‖γ j‖₊) (Finset.mem_univ _)
  · apply Finset.sup_le
    intro j _
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [← (he i).1]
    exact Finset.le_sup (f := fun a => ‖β a‖₊) (Finset.mem_univ _)

lemma Small.visit {m : ℕ} (hm : Small d m) (h : Presented d β Q)
    {b : Fin s} (hb : b ∈ dominantIndices β) (hc : Control d β Q b (exponent d)) :
    Visit d β Q b (exponent d) m := by
  obtain ⟨hl,_,_,_,g,hg⟩ := hm
  apply late_visit h hb (Nat.succ_pos _) hc hl
  rwa [part_eq h g,same_radius h g]

theorem Small.live {m : ℕ} (hm : Small d m) : live d = true := by
  obtain ⟨_,_,_,hp,_⟩ := hm.2
  obtain ⟨_,_,_,b,h,hb,hc,ht⟩ := exponent_spec (presented_iff.mp hp).1
  obtain ⟨z,hz,_⟩ := hm.visit h hb hc
  exact (ht m (Nat.cast_le.mpr ((price_ge d).trans hm.1.le))).mp ⟨z,hz⟩

/-- The same presentation and reference work for every late visit.
The displayed strict bound has nth power sep(T)^(-m), n > 0. -/
theorem persistent (hl : live d = true) :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s), Presented d β Q ∧
      b ∈ dominantIndices β ∧
      (∀ x : ℝ, (exponent d : ℝ) ≤ x → (fibre d β Q b x).Nonempty) ∧
      ∀ m, Small d m → Visit d β Q b (exponent d) m := by
  obtain ⟨s,β,Q,b,h,hb,hc,ht⟩ := live_spec hl
  exact ⟨s,β,Q,b,h,hb,fun x hx => (ht x hx).mpr rfl,fun _ hm => hm.visit h hb hc⟩

def seedWith (roots : Datum → List ℕ) (d : Datum) : Seed :=
  ((price d,scale d),bif live d then roots d else [])

theorem seedWith_comp {roots : Datum → List ℕ} (hr : Computable roots) :
    Computable (seedWith roots) :=
  (price_computable.pair scale_comp).pair (Computable.cond live_comp hr (Computable.const []))

theorem seedWith_spec {roots : Datum → List ℕ} {valid : ℕ → Prop} {hit : ℕ → ℕ → Prop}
    (hr : ∀ d, live d = true → ∀ j ∈ roots d, valid j)
    (hc : ∀ d m, Small d m → ∃ j ∈ roots d, hit j m) :
    SeedSpec (seedWith roots) valid hit := by
  constructor
  · intro d j hj
    cases hl : live d with
    | false => simp [seedWith,hl] at hj
    | true => exact hr d hl j (by simpa [seedWith,hl] using hj)
  · intro d s β Q h
    have hp : d.1.1.length * scale d ≤ price d := by unfold price cut; omega
    refine ⟨_,gap_spec h hp,?_⟩
    intro m hm he
    have hs : Small d m := ⟨hm,s,β,Q,h,he⟩
    simpa only [seedWith,hs.live,Bool.cond_true] using hc d m hs

def seed := seedWith (fun d => [Encodable.encode d])

theorem seed_comp : Computable seed :=
  seedWith_comp (Computable.list_cons.comp Computable.encode (Computable.const []))

lemma data_roundtrip (d : Datum) : readData (Encodable.encode d) = d := by
  unfold readData
  rw [Encodable.encodek]; rfl

theorem seed_spec : SeedSpec seed (fun j => live (readData j) = true)
    (fun j => Small (readData j)) := by
  apply seedWith_spec
  · intro d hl j hj
    rw [List.mem_singleton.mp hj,data_roundtrip]; exact hl
  · intro d m hm
    exact ⟨_,List.mem_singleton_self _,by rw [data_roundtrip]; exact hm⟩

theorem zero_covered (h : Presented d β Q) {m : ℕ} (hm : price d < m)
    (hz : dominantPart β Q m m = 0) :
    Encodable.encode d ∈ (seed d).2 ∧ Small d m := by
  have hr := rho_pos (sampled h).1 (sampled h).2.2.1
  have hw := div_pos hr (sep_pos (scale d))
  have hs : Small d m := ⟨hm,s,β,Q,h,by rw [hz,abs_zero]; exact (pow_pos hw _).le⟩
  exact ⟨by simp [seed,seedWith,hs.live],hs⟩

end Row31.Ladder
end
