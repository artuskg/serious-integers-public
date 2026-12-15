import row31_charts.Fibre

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

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum} {b : Fin s}
    {v u : ℕ → ℝ} {p : Pattern} {off : ℕ}

/-- Slots 2 and 3 store the inverse of an arbitrary dominant base.
In particular no sign or fixed-top hypothesis is needed. -/
structure Anchor (v : ℕ → ℝ) (d : Datum) (p : Pattern) (β : Fin s → ℂ)
    (Q : Fin s → ℂ[X]) (b : Fin s) : Prop extends Frame v d p β Q where
  presented : Presented d β Q
  dom : b ∈ dominantIndices β
  inverse : decode v (pair 2) = (β b)⁻¹

def reference (d : Datum) (p : Pattern) : Formula :=
  someOf (dom p) fun i => equal (mul (base d.1.1.length 0 i) (pair 2)) one

lemma reference_spec (f : Frame v d p β Q) (h : Presented d β Q) :
    evalFormula v (reference d p) ↔ ∃ b, Anchor v d p β Q b := by
  rw [reference,some_spec,f.exists_dom]
  refine exists_congr fun i => ?_
  rw [equal_spec,mul_val,f.bases,one_val]
  constructor
  · rintro ⟨hi,he⟩
    exact ⟨f,h,hi,by
      apply mul_left_cancel₀ (f.sample.2.2.1 i)
      exact he.trans (mul_inv_cancel₀ (f.sample.2.2.1 i)).symm⟩
  · exact fun a => ⟨a.dom,by rw [a.inverse,mul_inv_cancel₀ (f.sample.2.2.1 i)]⟩

def ratio (d : Datum) (p : Pattern) (off i : ℕ) :=
  if i ∈ dom p then mul (base d.1.1.length off i) (pair (off+2)) else one

def onOrbit (d : Datum) (p : Pattern) (off : ℕ) :=
  both (allOf (idx p) fun i => eq (norm2 (w i)) (.lit 1))
    (allOf (vectors (radius d p.length) p.length) fun e =>
      implies (equal (mono p (ratio d p off) e) one) (equal (mono p w e) one))

lemma ratio_spec (f : Anchor v d p β Q b) (h : ∀ i, u (off+i) = v i) (i : Fin s) :
    decode u (ratio d p off i) = phases β b i := by
  by_cases hi : i ∈ dominantIndices β
  · simp only [ratio,(f.toFrame.dom i).mpr hi,↓reduceIte,mul_val,shift_base h,f.bases,
      shift_pair h,f.inverse,phases,hi,div_eq_mul_inv]
  · simp only [ratio,mt (f.toFrame.dom i).mp hi,↓reduceIte,one_val,phases,hi,
      div_self (f.sample.2.2.1 b)]

lemma onOrbit_spec (f : Anchor v d p β Q b) (h : ∀ i, u (off+i) = v i) :
    evalFormula u (onOrbit d p off) ↔ readW u s ∈ orbit d β b := by
  have hl := f.len
  subst s
  have he := ratio_spec f h
  have hu : ∀ i : Fin p.length, ‖decode u (ratio d p off i)‖ = 1 :=
    fun i => (congrArg norm (he i)).trans (phase_unit f.presented b f.dom i)
  have hz : (fun i : Fin p.length => decode u (ratio d p off i)) = phases β b := funext he
  rw [onOrbit,both_spec,idx_all rfl,all_spec]
  change _ ↔ Admissible _ _ _
  simp only [unit_spec,Admissible,readW]
  refine and_congr_right fun hw => ?_
  constructor
  · intro ht e hb
    have he' := ht (List.ofFn e) ((box_vectors _ _ _).mpr ⟨e,hb,rfl⟩)
    rw [implies_spec,equal_spec,equal_spec,one_val,mono_val u p _ hu,hz,mono_val u p w hw] at he'
    exact he'
  · intro ht xs hxs
    obtain ⟨e,hb,rfl⟩ := (box_vectors _ _ _).mp hxs
    rw [implies_spec,equal_spec,equal_spec,one_val,mono_val u p _ hu,hz,mono_val u p w hw]
    exact ht e hb

def formTerm (d : Datum) (p : Pattern) (off j : ℕ) :=
  Encode.sum ((dom p).map fun i => mul (poly d.1.1.length off p i (.var j)) (w i))

lemma formTerm_spec (f : Anchor v d p β Q b) (h : ∀ i, u (off+i) = v i) (j : ℕ) :
    decode u (formTerm d p off j) = form β Q (u j) (readW u s) := by
  rw [formTerm,sum_val,List.map_map,← List.sum_toFinset _ (dom_nodup p),form]
  symm
  apply Finset.sum_bij (fun i _ => i.val)
  · exact fun i hi => List.mem_toFinset.mpr ((f.toFrame.dom i).mpr hi)
  · exact fun _ _ _ _ he => Fin.ext he
  · intro l hl
    have hm := List.mem_toFinset.mp hl
    let i : Fin s := ⟨l,f.len ▸ dom_bound hm⟩
    exact ⟨i,(f.toFrame.dom i).mp hm,rfl⟩
  · intro i _
    rw [Function.comp_apply,mul_val,f.toArraySpec.eval h]
    rfl

def atZero (d : Datum) (p : Pattern) (off j : ℕ) :=
  both (onOrbit d p off) (equal (formTerm d p off j) (real (.lit 0)))

lemma zero_spec (f : Anchor v d p β Q b) (h : ∀ i, u (off+i) = v i) (j : ℕ) :
    evalFormula u (atZero d p off j) ↔ readW u s ∈ fibre d β Q b (u j) := by
  rw [atZero,both_spec,onOrbit_spec f h,equal_spec,formTerm_spec f h,
    real_val,Term.val,Int.cast_zero,Complex.ofReal_zero]
  rfl

def nearTest (p : Pattern) (j : ℕ) := allOf (idx p) fun i =>
  let a := w i
  let c := pair (2*p.length + 2*i)
  Encode.lt (norm2 (sub a.1 c.1, sub a.2 c.2)) (square (.var j))

lemma near_spec (f : Anchor v d p β Q b) {t : ℕ → ℝ} (h : ∀ i, u (2*p.length+i) = t i)
    (j : ℕ) (hj : 0 < u j) :
    evalFormula u (nearTest p j) ↔ ‖readW u s - readW t s‖ < u j := by
  rw [nearTest,idx_all f.len,pi_norm_lt_iff hj]
  refine forall_congr' fun i => ?_
  let a := w i
  let c := pair (2*p.length + 2*i)
  have e : decode u (sub a.1 c.1,sub a.2 c.2) = (readW u s - readW t s) i := by
    rw [Pi.sub_apply,readW,readW,w,← shift_pair h]
    apply Complex.ext <;> simp [a,c,w,decode,sub,val_plus,val_minus,sub_eq_add_neg]
  rw [lt_spec,norm_val,e,square,val_times,Term.val,← sq,sq_lt_sq₀ (norm_nonneg _) hj.le]

end Row31.Ladder
end
