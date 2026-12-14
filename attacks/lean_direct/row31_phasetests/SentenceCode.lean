import row31_phasetests.TermOps
import row31_phasetests.FormulaCode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Hermite Phase.Encode

instance any_formula {α : Type} [Data α] : Prog (@someOf α) := by unfold someOf either; code_proof
instance all_formula {α : Type} [Data α] : Prog (@allOf α) := by unfold allOf both; code_proof

instance enc_both : Prog both := by
  unfold both
  code_proof

instance enc_either : Prog either := by
  unfold either
  code_proof

instance enc_implies : Prog implies := by
  unfold implies
  code_proof

instance enc_Phase_Encode_bind : Prog Phase.Encode.bind := by
  unfold Phase.Encode.bind
  code_proof

instance enc_universal : Prog universal := by
  unfold universal
  code_proof

instance enc_sub : Prog sub := by
  unfold sub
  code_proof

instance enc_Phase_Encode_eq : Prog Phase.Encode.eq := by
  unfold Phase.Encode.eq
  code_proof

instance enc_Phase_Encode_le : Prog Phase.Encode.le := by
  unfold Phase.Encode.le
  code_proof

instance enc_Phase_Encode_lt : Prog Phase.Encode.lt := by
  unfold Phase.Encode.lt
  code_proof

instance enc_number : Prog number := by
  unfold number
  code_proof

instance enc_total : Prog total := by
  unfold total
  code_proof

instance enc_real : Prog real := by
  unfold real
  code_proof

instance enc_pair : Prog pair := by
  unfold pair
  code_proof

instance enc_bar : Prog bar := by
  unfold bar
  code_proof

instance enc_add : Prog add := by
  unfold add
  code_proof

instance enc_mul : Prog mul := by
  unfold mul
  code_proof

instance enc_power : Prog power := by
  unfold power
  code_proof

instance enc_zpower : Prog zpower := by
  unfold zpower
  simp only [← Bool.cond_decide,d_neg]
  code_proof

instance enc_equal : Prog equal := by
  unfold equal
  code_proof

instance enc_norm2 : Prog norm2 := by
  unfold norm2
  code_proof

instance enc_nz : Prog nz := by
  unfold nz
  code_proof

instance enc_sum : Prog sum := by
  unfold sum
  code_proof

instance enc_product : Prog product := by
  unfold product
  code_proof

instance enc_idx : Prog idx := by
  unfold idx
  code_proof

instance enc_deg : Prog deg := by
  unfold deg
  code_proof

instance enc_dom : Prog dom := by
  unfold dom
  code_proof

instance enc_top : Prog top := by
  unfold top
  code_proof

instance enc_width : Prog width := by
  unfold width
  code_proof

instance enc_base : Prog base := by
  unfold base
  code_proof

instance enc_coeff : Prog coeff := by
  unfold coeff
  simp only [← Bool.cond_decide,d_le]
  code_proof

instance enc_poly : Prog poly := by
  unfold poly
  code_proof

instance enc_presentation : Prog presentation := by
  unfold presentation
  simp only [← Bool.cond_decide,d_mem]
  code_proof

instance enc_fixed : Prog fixed := by
  unfold fixed
  code_proof

instance enc_mono : Prog mono := by
  unfold mono
  code_proof

instance enc_w : Prog w := by
  unfold w
  code_proof

instance enc_torus : Prog torus := by
  unfold torus
  simp only [← Bool.cond_decide,d_mem]
  code_proof

instance enc_linear : Prog linear := by
  unfold linear
  code_proof

instance enc_lead : Prog lead := by
  unfold lead
  code_proof

instance enc_stable : Prog stable := by
  unfold stable
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance machine_id {α : Type} [Model α] : Prog (@id α) := progId

instance enc_critical : Prog critical := by
  unfold critical
  simp only [← Bool.cond_decide,d_or,d_eq]
  code_proof

def byIndex {α : Type} (a b c d : α) (f : ℕ → α) (n : ℕ) :=
  if n = 0 then a else if n = 1 then b else if n = 2 then c else if n = 3 then d else f (n-4)

instance prog_byIndex {α : Type} [Model α] : Prog (@byIndex α) := by
  unfold byIndex
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance enc_question : Prog question := by
  have h : Prog (fun (d : Datum) (p : Pattern) =>
      let r := someOf (dom p) (fixed d.1.1.length p)
      byIndex (.neg r) (both r (lead d p)) (both r (stable d p none))
        (critical d.1.1.length p) (fun n => both r (stable d p (some n)))) := by code_proof
  apply h.change
  funext d p n
  match n with
  | 0 | 1 | 2 | 3 | _+4 => rfl

theorem sentence_prog : Prog sentence := by
  unfold sentence
  simp only [← Bool.cond_decide,d_eq]
  code_proof

end Row31.Machine
