import row31_charts.Pair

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
    {v : ℕ → ℝ} {p : Pattern}

def regular (d : Datum) (n : ℕ) (p : Pattern) : Formula :=
  universal 1 (implies (Encode.le (number n) (.var 0)) (allOf (idx p) fun i =>
    nz (poly d.1.1.length 1 p i (.var 0))))

lemma regular_spec (f : Frame v d p β Q) (n : ℕ) :
    evalFormula v (regular d n p) ↔
      ∀ x : ℝ, (n : ℝ) ≤ x → ∀ i, (Q i).eval (x : ℂ) ≠ 0 := by
  rw [regular,universal_spec]
  have aux (u : ℕ → ℝ) (h : ∀ i, u (1+i) = v i) :
      evalFormula u (implies (Encode.le (number n) (.var 0)) (allOf (idx p) fun i =>
        nz (poly d.1.1.length 1 p i (.var 0)))) ↔
      ((n : ℝ) ≤ u 0 → ∀ i, (Q i).eval (u 0 : ℂ) ≠ 0) := by
    rw [implies_spec,le_spec,idx_all f.len]
    simp only [number,Term.val,Int.cast_natCast,nz_spec,f.toArraySpec.eval h]
  constructor
  · exact fun ht x => (aux (push x v) (fun i => by rw [add_comm]; rfl)).mp
      (ht _ (fun i => by rw [add_comm]; rfl))
  · exact fun ht u h => (aux u h).mpr (ht (u 0))

def regularTrial (d : Datum) (n : ℕ) :=
  bif Phase.valid d then checkAll regular d n else true

theorem regular_comp : Computable₂ regularTrial := by
  have : Prog regular := by unfold regular; code_proof
  apply toComp₂
  unfold regularTrial
  code_proof

lemma regular_total (d : Datum) : ∃ n, regularTrial d n = true := by
  cases hv : Phase.valid d with
  | false => exact ⟨0,by simp [regularTrial,hv]⟩
  | true =>
    have hg := (valid_iff d).mp hv
    obtain ⟨s,β,Q,h⟩ := (CheckP5.guard_iff d).mp hg
    have hev : ∀ᶠ n : ℕ in atTop, ∀ i, ∀ x : ℝ, (n : ℝ) ≤ x → (Q i).eval (x : ℂ) ≠ 0 := by
      rw [eventually_all]
      intro i
      obtain ⟨M,hM⟩ := ((Q i).roots.toFinset.finite_toSet.image Complex.re).bddAbove
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop M)]
        with n hn x hx hx'
      have ht : (x : ℂ) ∈ (Q i).roots.toFinset := Multiset.mem_toFinset.mpr
        ((mem_roots ((sampled h).2.2.2.1 i)).mpr hx')
      exact (hn.trans_le hx).not_ge (hM ⟨_,ht,Complex.ofReal_re _⟩)
    obtain ⟨n,hn⟩ := hev.exists
    refine ⟨n,?_⟩
    rw [regularTrial,hv,Bool.cond_true,checkAll_iff]
    intro p hp v _ ha
    have a := unpack_spec v d.1.1.length p
    have f := make_frame a hp ((checks_iff a).mp ha)
    obtain ⟨e,he⟩ := same_form h (presented_iff.mpr ⟨hg,f.sample⟩)
    apply (regular_spec f n).mpr
    intro x hx i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [← (he j).2]
    exact hn j x hx

def regularCut (d : Datum) := Nat.find (regular_total d)

theorem regularCut_comp : Computable regularCut := least_comp regular_comp regular_total

theorem after_regular (g : Presented d β Q) {x : ℝ} (hx : (regularCut d : ℝ) ≤ x)
    (i : Fin s) : (Q i).eval (x : ℂ) ≠ 0 := by
  have hv := (valid_iff d).mpr (presented_iff.mp g).1
  have ht : regularTrial d (regularCut d) = true := Nat.find_spec (regular_total d)
  rw [regularTrial,hv,Bool.cond_true,checkAll_iff] at ht
  obtain ⟨v,hv',f,_⟩ := pack (sampled g) 0
  exact (regular_spec f _).mp (ht _ (sample_shape f.sample) v hv' f.presentation) x hx i

/-- Closed bound on a persistent family, with no EV comparison. -/
theorem pair_clear {γ : Fin 2 → ℂ} {R : Fin 2 → ℂ[X]} (h : Presented d γ R)
    (hd : dominantIndices γ = Finset.univ) (hq : R 0 = R 1)
    (k m : ℕ) (hm : regularCut d ≤ m) : test d (k,m) = false := by
  apply Bool.eq_false_iff.mpr
  exact mt (pair_test h hd hq k m).mp
    (by simpa only [Complex.ofReal_natCast] using after_regular h (Nat.cast_le.mpr hm) 0)

end Row31.Ladder
end
