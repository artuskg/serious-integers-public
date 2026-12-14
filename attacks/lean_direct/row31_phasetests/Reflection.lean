import row31_phasetests.Danger

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Phase.Encode
open Polynomial
open Row31.Hermite
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open scoped ComplexConjugate

variable {s k off : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}
    {v u : ℕ → ℝ} {p : Pattern}

def withUnit (d : Datum) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (ν : ℂ) : ℕ → Prop
  | 3 => Risk β Q ν
  | n => condition d β Q n

lemma some_unit (d : Datum) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (n : ℕ) :
    (∃ ν, withUnit d β Q ν n) ↔ condition d β Q n := by
  match n with
  | 3 => exact risk_iff β Q
  | 0 | 1 | 2 | _+4 => exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩

lemma with_ref (f : Frame v d p β Q) {a : Formula} {P : Fin s → Prop}
    (h : ∀ i, Ref β Q i → (evalFormula v a ↔ P i)) :
    evalFormula v (both (someOf (dom p) (fixed d.1.1.length p)) a) ↔ ∃ i, Ref β Q i ∧ P i := by
  rw [both_spec,f.reference]
  exact ⟨fun ⟨⟨i,hi⟩,ha⟩ => ⟨i,hi,(h i hi).mp ha⟩,
    fun ⟨i,hi,ha⟩ => ⟨⟨i,hi⟩,(h i hi).mpr ha⟩⟩

theorem question_spec (f : Frame v d p β Q) (hg : CheckP5.guard d) (n : ℕ) :
    evalFormula v (question d p n) ↔ withUnit d β Q (decode v (pair 2)) n := by
  match n with
  | 0 =>
    rw [question,evalFormula,f.reference]
    rfl
  | 1 => exact with_ref f (P := NegativeLead d β Q) (fun _ hb => lead_spec f hg hb)
  | 2 => exact with_ref f (P := fun i => ∃ y, Lower d β Q i y) (fun _ hb => stable_spec f hg hb none)
  | 3 => exact critical_spec f
  | n+4 => exact with_ref f (P := fun i => Lower d β Q i n) (fun _ hb => stable_spec f hg hb (some n))

theorem patterns_proved : PatternSpec := by
  intro d hg n p hp
  constructor
  · rintro ⟨v,_,ha,hq⟩
    have a := unpack_spec v d.1.1.length p
    have f := make_frame a hp ((checks_iff a).mp ha)
    exact ⟨_,_,_,f.sample,f.shape,(some_unit _ _ _ n).mp ⟨_,(question_spec f hg n).mp hq⟩⟩
  · rintro ⟨s,β,Q,hs,rfl,hc⟩
    obtain ⟨ν,hν⟩ := (some_unit _ _ _ n).mpr hc
    obtain ⟨v,hv,f,he⟩ := pack hs ν
    exact ⟨v,hv,f.presentation,(question_spec f hg n).mpr (he.symm ▸ hν)⟩

theorem reflection_proved : Reflection := reflection_of_patterns patterns_proved

end Row31.Phase.Encode
end
