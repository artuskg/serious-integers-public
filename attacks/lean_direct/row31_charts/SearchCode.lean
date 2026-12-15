import row31_charts.Decision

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


instance prog_reference : Prog reference := by unfold reference; code_proof
instance prog_ratio : Prog ratio := by
  unfold ratio
  simp only [← Bool.cond_decide,d_mem]
  code_proof
instance prog_onOrbit : Prog onOrbit := by unfold onOrbit; code_proof
instance prog_formTerm : Prog formTerm := by unfold formTerm; code_proof
instance prog_atZero : Prog atZero := by unfold atZero; code_proof
instance prog_square : Prog square := by unfold square; code_proof
instance prog_nearTest : Prog nearTest := by unfold nearTest; code_proof
instance prog_zerosAt : Prog zerosAt := by unfold zerosAt; code_proof
instance prog_closeZero : Prog closeZero := by unfold closeZero; code_proof
instance prog_farTest : Prog farTest := by unfold farTest; code_proof
instance prog_powTerm : Prog powTerm := by unfold powTerm; code_proof
instance prog_good : Prog good := by unfold good; code_proof
instance prog_tailTest : Prog tailTest := by unfold tailTest; code_proof
instance prog_all : Prog checkAll := by
  unfold checkAll
  simp only [← Bool.cond_decide,d_eq]
  code_proof
instance prog_branch : Prog branch := by unfold branch; code_proof
instance prog_valid : Prog Phase.valid := fromComp valid_comp

def trial (d : Datum) (n : ℕ) : Bool :=
  bif Phase.valid d then branch d false (n+1) || branch d true (n+1) else true

theorem trial_comp : Computable₂ trial := by
  apply toComp₂
  unfold trial
  code_proof

theorem trial_total (d : Datum) : ∃ n, trial d n = true := by
  cases hv : Phase.valid d with
  | false => exact ⟨0,by simp [trial,hv]⟩
  | true =>
    have hg := (valid_iff d).mp hv
    obtain ⟨n,l,h⟩ := witness_exists hg
    refine ⟨n,?_⟩
    rw [trial,hv,Bool.cond_true,Bool.or_eq_true]
    cases l
    · exact .inl ((branch_iff hg _ _).mpr h)
    · exact .inr ((branch_iff hg _ _).mpr h)

def exponent (d : Datum) : ℕ := Nat.find (trial_total d) + 1

theorem exponent_comp : Computable exponent :=
  Primrec.succ.to_comp.comp (least_comp trial_comp trial_total)

def live (d : Datum) : Bool := Phase.valid d && !(branch d false (exponent d))

theorem live_comp : Computable live := by
  have : Prog exponent := fromComp exponent_comp
  apply toComp
  unfold live
  code_proof

theorem exponent_spec {d : Datum} (hg : CheckP5.guard d) :
    Witness d (live d) (exponent d) := by
  have hv := (valid_iff d).mpr hg
  have h := Nat.find_spec (trial_total d)
  rw [trial,hv,Bool.cond_true,Bool.or_eq_true] at h
  by_cases hb : branch d false (exponent d) = true
  · simpa only [live,hv,hb,Bool.not_true,Bool.true_and] using (branch_iff hg false _).mp hb
  · have hl : live d = true := by simp [live,hv,Bool.eq_false_iff.mpr hb]
    rw [hl]
    exact (branch_iff hg true _).mp (h.resolve_left hb)

lemma live_spec {d : Datum} (hl : live d = true) : Witness d true (exponent d) := by
  have hv := (Bool.and_eq_true _ _).mp hl
  rw [← hl]
  exact exponent_spec ((valid_iff d).mp hv.1)

end Row31.Ladder
end
