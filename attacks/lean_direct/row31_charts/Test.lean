import row31_charts.Narrow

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

/-- Only finite, algebraic operations occur in the remaining test. -/
def Threat (d : Datum) (k m : ℕ) : Prop :=
  ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Presented d β Q ∧
    (dominantPart β Q m m = 0 ∨
      ∃ i ∈ subIndices β, |dominantPart β Q m m| ≤ (‖β i‖ * sep k)^m)

def topTerm (d : Datum) (m : ℕ) (p : Pattern) : Term :=
  (Encode.sum ((dom p).map fun i => mul (poly d.1.1.length 0 p i (number m))
    (power (base d.1.1.length 0 i) m))).1

theorem top_val (f : Frame v d p β Q) (m : ℕ) :
    (topTerm d m p).val v = dominantPart β Q m m := by
  unfold topTerm dominantPart
  change (decode v _).re = _
  congr 1
  rw [sum_val,List.map_map,← List.sum_toFinset _ (dom_nodup p)]
  symm
  apply Finset.sum_bij (fun i _ => i.val)
  · exact fun i hi => List.mem_toFinset.mpr ((f.dom i).mpr hi)
  · exact fun _ _ _ _ he => Fin.ext he
  · intro l hl
    let i : Fin s := ⟨l,f.len ▸ dom_bound (List.mem_toFinset.mp hl)⟩
    exact ⟨i,(f.dom i).mp (List.mem_toFinset.mp hl),rfl⟩
  · intro i _
    simp [mul_val,power_val,f.bases,f.toArraySpec.eval (off := 0) (u := v)
      (fun j => by simp),number,Term.val]

def compareTerm (d : Datum) (k m : ℕ) (p : Pattern) (i : ℕ) :=
  Encode.le (times (square (topTerm d m p)) (powTerm (square (number (k+1))) m))
    (powTerm (times (norm2 (base d.1.1.length 0 i)) (square (number (k+2)))) m)

lemma test_le (a b : ℝ) (hb : 0 ≤ b) (k m : ℕ) :
    a^2 * (((k : ℝ)+1)^2)^m ≤ (b^2*((k : ℝ)+2)^2)^m ↔ |a| ≤ (b * sep k)^m := by
  have he : sep k = ((k : ℝ)+2)/((k : ℝ)+1) := by unfold sep; field_simp; ring
  rw [he,← mul_div_assoc,div_pow,le_div_iff₀ (by positivity),
    ← mul_pow,pow_right_comm ((k : ℝ)+1) 2 m,pow_right_comm (b*((k : ℝ)+2)) 2 m,
    ← sq_abs a,← mul_pow,sq_le_sq₀ (by positivity) (by positivity)]

lemma compare_spec (f : Frame v d p β Q) (k m : ℕ) (i : Fin s) :
    evalFormula v (compareTerm d k m p i) ↔
      |dominantPart β Q m m| ≤ (‖β i‖ * sep k)^m := by
  have he (a : Term) : (square a).val v = (a.val v)^2 := by rw [square,val_times,sq]
  have hnum (j : ℕ) : (number j).val v = (j : ℝ) := by simp [number,Term.val]
  simp only [compareTerm,le_spec,val_times,powTerm_val,he,top_val f,norm_val,f.bases,
    hnum,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact test_le _ _ (norm_nonneg (β i)) k m

def clearTerm (k : ℕ) (d : Datum) (m : ℕ) (p : Pattern) :=
  both (.neg (.zero (topTerm d m p))) (allOf (idx p) fun i =>
    if i ∈ dom p then ok else .neg (compareTerm d k m p i))

theorem clear_spec (f : Frame v d p β Q) (k m : ℕ) :
    evalFormula v (clearTerm k d m p) ↔
      ¬(dominantPart β Q m m = 0 ∨
        ∃ i ∈ subIndices β, |dominantPart β Q m m| ≤ (‖β i‖ * sep k)^m) := by
  rw [clearTerm,both_spec,evalFormula,evalFormula,top_val f,idx_all f.len,
    not_or,not_exists]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  by_cases hi : i ∈ dominantIndices β
  · simp [(f.dom i).mpr hi,ok,evalFormula,Term.val,subIndices,hi]
  · simp only [mt (f.dom i).mp hi,↓reduceIte,evalFormula,compare_spec f,subIndices,
      Finset.mem_sdiff,Finset.mem_univ,hi,not_false_eq_true,true_and]

def test (d : Datum) (z : ℕ × ℕ) := Phase.valid d && !(checkAll (clearTerm z.1) d z.2)

theorem test_comp : Computable₂ test := by
  have : Prog topTerm := by unfold topTerm; code_proof
  have : Prog compareTerm := by unfold compareTerm; code_proof
  have : Prog clearTerm := by
    unfold clearTerm ok
    simp only [← Bool.cond_decide,d_mem]
    code_proof
  apply toComp₂
  unfold test
  code_proof

theorem test_iff (d : Datum) (k m : ℕ) : test d (k,m) = true ↔ Threat d k m := by
  rw [test,Bool.and_eq_true,valid_iff,Bool.not_eq_true',← Bool.not_eq_true,checkAll_iff]
  constructor
  · rintro ⟨hg,hn⟩
    push Not at hn
    obtain ⟨p,hp,v,_,ha,ht⟩ := hn
    have a := unpack_spec v d.1.1.length p
    have f := make_frame a hp ((checks_iff a).mp ha)
    exact ⟨_,_,_,presented_iff.mpr ⟨hg,f.sample⟩,not_not.mp (mt (clear_spec f k m).mpr ht)⟩
  · rintro ⟨s,β,Q,h,hv⟩
    obtain ⟨v,hv',f,_⟩ := pack (sampled h) 0
    exact ⟨(presented_iff.mp h).1,fun hh =>
      (clear_spec f k m).mp (hh _ (sample_shape f.sample) v hv' f.presentation) hv⟩

end Row31.Ladder
end
