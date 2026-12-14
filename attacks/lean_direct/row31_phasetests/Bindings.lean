import row31_phasetests.Pack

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

variable {b : Fin s}

lemma Frame.dom (f : Frame v d p β Q) (i : Fin s) :
    (i : ℕ) ∈ Encode.dom p ↔ i ∈ dominantIndices β := by
  rw [f.shape,profile_dom]

lemma Frame.exists_dom (f : Frame v d p β Q) (P : ℕ → Prop) :
    (∃ i ∈ Encode.dom p, P i) ↔ ∃ i ∈ dominantIndices β, P (i : ℕ) := by
  constructor
  · rintro ⟨j,hj,h⟩
    let i : Fin s := ⟨j,f.len ▸ dom_bound hj⟩
    exact ⟨i,(f.dom i).mp hj,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨i,(f.dom i).mpr hi,h⟩

lemma Frame.top (f : Frame v d p β Q) : Encode.top p = dominantDegree β Q := by
  rw [f.shape,profile_top]

lemma Frame.deg (f : Frame v d p β Q) (i : Fin s) : Encode.deg p i = (Q i).natDegree := by
  rw [f.shape,profile_deg]

lemma Frame.fixed (f : Frame v d p β Q) (i : Fin s) :
    evalFormula v (Encode.fixed d.1.1.length p i) ↔
      β i = (dominantModulus β : ℂ) ∧ 0 < ((Q i).coeff (dominantDegree β Q)).re := by
  rw [Encode.fixed,both_spec,equal_spec,real_val,f.bases,Term.val,f.rho,evalFormula,f.top]
  exact and_congr_right fun _ => by rw [← f.coeffs]; rfl

lemma Frame.reference (f : Frame v d p β Q) :
    evalFormula v (someOf (Encode.dom p) (Encode.fixed d.1.1.length p)) ↔ ∃ b, Ref β Q b := by
  rw [some_spec,f.exists_dom]
  exact exists_congr fun i => and_congr_right fun _ => f.fixed i

def readW (u : ℕ → ℝ) (s : ℕ) : Fin s → ℂ := fun i => decode u (w i)

lemma torus_iff (f : Frame v d p β Q) (hg : CheckP5.guard d) (hb : Ref β Q b)
    (h : ∀ i, u (off+i) = v i) :
    evalFormula u (torus d p off) ↔ Admissible (phases β b) (radius d s) (readW u s) := by
  have hl := f.len
  subst s
  apply torus_spec u d p off (phases β b) (phase_unit (presented_iff.mpr ⟨hg,f.sample⟩) b hb.1)
  intro i
  by_cases hi : i ∈ dominantIndices β
  · simp only [(f.dom i).mpr hi,↓reduceIte,mul_val,real_val,shift_base h,f.bases,Term.val,
      h 1,f.inv,Complex.ofReal_inv,phases,hi,hb.2.1,div_eq_mul_inv]
  · simp only [mt (f.dom i).mp hi,↓reduceIte,one_val,phases,hi,div_self (f.sample.2.2.1 b)]

lemma linear_val (f : Frame v d p β Q) (u : ℕ → ℝ) (c : ℕ → Z) (z : Fin s → ℂ)
    (hc : ∀ i : Fin s, decode u (c i) = z i) :
    (linear p c).val u = linearTest β z (readW u s) := by
  rw [linear,total_val,List.map_map,← List.sum_toFinset _ (dom_nodup p),linearTest,Complex.re_sum]
  symm
  apply Finset.sum_bij (fun i _ => i.val)
  · exact fun i hi => List.mem_toFinset.mpr ((f.dom i).mpr hi)
  · exact fun _ _ _ _ he => Fin.ext he
  · intro l hl
    have hm := List.mem_toFinset.mp hl
    let i : Fin s := ⟨l,f.len ▸ dom_bound hm⟩
    exact ⟨i,(f.dom i).mp hm,rfl⟩
  · intro i _
    rw [← hc i,readW,← mul_val]
    rfl

lemma lead_spec (f : Frame v d p β Q) (hg : CheckP5.guard d) (hb : Ref β Q b) :
    evalFormula v (lead d p) ↔ NegativeLead d β Q b := by
  rw [lead,bind_spec]
  have aux (u : ℕ → ℝ) (hu : ∀ i, u (2*p.length+i) = v i) :
      evalFormula u (both (torus d p (2*p.length))
        (lt (linear p (fun i => coeff d.1.1.length (2*p.length) p i (top p))) (.lit 0))) ↔
      Admissible (phases β b) (radius d s) (readW u s) ∧
        linearTest β (fun i => (Q i).coeff (dominantDegree β Q)) (readW u s) < 0 := by
    rw [both_spec,torus_iff f hg hb hu,lt_spec,Term.val,Int.cast_zero,
      linear_val f u _ (fun i => (Q i).coeff (dominantDegree β Q))
        (fun i => by rw [shift_coeff hu,f.coeffs,f.top])]
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨_,(aux u hu).mp h⟩
  · rintro ⟨z,hz⟩
    obtain ⟨u,hu,he⟩ := fill_w z v
    rw [← f.len] at hu
    exact ⟨u,hu,(aux u hu).mpr (by rw [show readW u s = z from funext he]; exact hz)⟩

def push (x : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ := Nat.casesOn i x v

lemma lower_spec (f : Frame v d p β Q) (hg : CheckP5.guard d) (hb : Ref β Q b)
    (t : ℕ → ℝ) (y : Term) (r : ℝ)
    (ho : ∀ u : ℕ → ℝ, (∀ i, u (2*p.length+1+i) = t i) → ∀ i, u (off+i) = v i)
    (hy : ∀ u : ℕ → ℝ, (∀ i, u (2*p.length+1+i) = t i) → y.val u = r) :
    let x := Term.var (2*p.length)
    evalFormula t (universal (2*p.length+1) (implies (both (le y x) (torus d p off))
      (le (.lit 0) (linear p (fun i => poly d.1.1.length off p i x))))) ↔ Lower d β Q b r := by
  intro x
  rw [universal_spec]
  have aux (u : ℕ → ℝ) (hu : ∀ i, u (2*p.length+1+i) = t i) :
      evalFormula u (implies (both (le y x) (torus d p off))
        (le (.lit 0) (linear p (fun i => poly d.1.1.length off p i x)))) ↔
        (r ≤ u (2*p.length) → Admissible (phases β b) (radius d s) (readW u s) →
          0 ≤ linearTest β (fun i => (Q i).eval (u (2*p.length) : ℂ)) (readW u s)) := by
    rw [implies_spec,both_spec,le_spec,hy u hu,torus_iff f hg hb (ho u hu),
      le_spec,Term.val,Term.val,Int.cast_zero,
      linear_val f u _ _ (fun i => f.toArraySpec.eval (ho u hu) i x),and_imp]
    rfl
  constructor
  · intro h a ha z hz
    obtain ⟨u,hu,he⟩ := fill_w z (push a t)
    have ht (i : ℕ) : u (2*p.length+1+i) = t i := by
      rw [f.len,show 2*s+1+i = 2*s+(i+1) by omega,hu]; rfl
    have h' := (aux u ht).mp (h u ht)
    rw [show readW u s = z from funext he,show u (2*p.length) = a by
      rw [f.len]; exact hu 0] at h'
    exact h' ha hz
  · intro h u hu
    exact (aux u hu).mpr fun ha hz => h _ ha _ hz

theorem stable_spec (f : Frame v d p β Q) (hg : CheckP5.guard d) (hb : Ref β Q b)
    (cut : Option ℕ) : evalFormula v (stable d p cut) ↔
      match cut with
      | none => ∃ y, Lower d β Q b y
      | some n => Lower d β Q b n := by
  cases cut with
  | none =>
    change (∃ y : ℝ, evalFormula (push y v) _) ↔ ∃ y, Lower d β Q b y
    refine exists_congr fun y => lower_spec (off := 2*p.length+1+1) f hg hb
      (push y v) (.var (2*p.length+1)) y ?_ ?_
    · intro u hu i
      rw [Nat.add_assoc,add_comm 1 i,hu]; rfl
    · exact fun _ hu => hu 0
  | some n =>
    exact lower_spec (off := 2*p.length+1) f hg hb v (number n) n
      (fun _ hu => hu) (by simp [number,Term.val])

end Row31.Phase.Encode
end
