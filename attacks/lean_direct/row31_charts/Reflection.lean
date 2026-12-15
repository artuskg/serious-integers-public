import row31_charts.Coordinates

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

lemma block {s : ℕ} {p : Pattern} (hl : p.length = s) (t : ℕ → ℝ) (a : Formula)
    (P : (Fin s → ℂ) → Prop)
    (h : ∀ u, (∀ i, u (2*p.length+i) = t i) → (evalFormula u a ↔ P (readW u s))) :
    evalFormula t (Encode.bind (2*p.length) a) ↔ ∃ z, P z := by
  rw [bind_spec]
  constructor
  · rintro ⟨u,hu,ha⟩
    exact ⟨_,(h u hu).mp ha⟩
  · rintro ⟨z,hz⟩
    obtain ⟨u,hu,he⟩ := fill_w z t
    rw [← hl] at hu
    exact ⟨u,hu,(h u hu).mpr (by rw [show readW u s = z from funext he]; exact hz)⟩

def zerosAt (d : Datum) (p : Pattern) :=
  let l := 2*p.length
  Encode.bind l (atZero d p (l+1) l)

theorem zerosAt_spec (f : Anchor v d p β Q b) (x : ℝ) :
    evalFormula (push x v) (zerosAt d p) ↔ (fibre d β Q b x).Nonempty := by
  apply block f.len (push x v) _ (fun z => z ∈ fibre d β Q b x)
  intro u hu
  have ht (i : ℕ) : u (2*p.length+1+i) = v i := by
    rw [Nat.add_assoc,add_comm 1 i,hu]; rfl
  rw [zero_spec f ht,show u (2*p.length) = x from hu 0]

def closeZero (d : Datum) (p : Pattern) :=
  let l := 2*p.length
  Encode.bind l (both (atZero d p (l+(l+3)) (l+(l+2))) (nearTest p (l+(l+1))))

def farTest (d : Datum) (p : Pattern) :=
  let l := 2*p.length
  Encode.bind l (both (onOrbit d p (l+3))
    (both (Encode.le (norm2 (formTerm d p (l+3) (l+2))) (square (.var l)))
      (.neg (closeZero d p))))

lemma offset {l : ℕ} {x δ y : ℝ} (h : ∀ i, u (l+i) = push y (push δ (push x v)) i) :
    (∀ i, u (l+3+i) = v i) ∧ u (l+2) = x ∧ u (l+1) = δ ∧ u l = y := by
  refine ⟨fun i => ?_,h 2,h 1,h 0⟩
  rw [Nat.add_assoc,add_comm 3 i,h]; rfl

lemma closeZero_spec (f : Anchor v d p β Q b) {x δ y : ℝ} (hδ : 0 < δ)
    (h : ∀ i, u (2*p.length+i) = push y (push δ (push x v)) i) :
    evalFormula u (closeZero d p) ↔ ∃ z ∈ fibre d β Q b x, ‖z - readW u s‖ < δ := by
  obtain ⟨ht,hx,hd,_⟩ := offset h
  apply block f.len u _ (fun z => z ∈ fibre d β Q b x ∧ ‖z - readW u s‖ < δ)
  intro r hr
  have h' (i : ℕ) : r (2*p.length+(2*p.length+3)+i) = v i := by
    rw [Nat.add_assoc,hr,ht]
  have he : 0 < r (2*p.length+(2*p.length+1)) := by rwa [hr,hd]
  rw [both_spec,zero_spec f h',near_spec f hr _ he,hr,hr,hx,hd]

theorem farTest_spec (f : Anchor v d p β Q b) (x : ℝ) {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y) :
    evalFormula (push y (push δ (push x v))) (farTest d p) ↔ Far d β Q b x δ y := by
  apply block f.len _ _ (fun w => w ∈ orbit d β b ∧ ‖form β Q x w‖ ≤ y ∧
    ∀ z ∈ fibre d β Q b x, δ ≤ ‖z - w‖)
  intro u h
  obtain ⟨ht,hx,_,he⟩ := offset h
  rw [both_spec,onOrbit_spec f ht,both_spec,le_spec,norm_val,formTerm_spec f ht,
    hx,square,val_times,Term.val,he,← sq,sq_le_sq₀ (norm_nonneg _) hy.le,
    evalFormula,closeZero_spec f hδ h]
  simp only [not_exists,not_and,not_lt]

def powTerm (a : Term) (n : ℕ) := Nat.repeat (times a) n (.lit 1)

lemma powTerm_val (a : Term) (n : ℕ) (v : ℕ → ℝ) : (powTerm a n).val v = a.val v ^ n := by
  induction n with
  | zero => change ((1 : ℤ) : ℝ) = _; rw [Int.cast_one,pow_zero]
  | succ n ih =>
    change (times a (powTerm a n)).val v = _
    rw [val_times,ih,pow_succ']

/-- The inner formula has free slots y, δ, x in that order. -/
def good (d : Datum) (p : Pattern) (n : ℕ) : Formula :=
  .neg (.ex (.ex (.ex (both (Encode.le (number n) (.var 2)) (both (.pos (.var 1))
    (both (Encode.le (times (.var 1) (powTerm (.var 2) n)) (.lit 1))
      (both (Encode.eq (.var 0) (powTerm (.var 1) n)) (farTest d p))))))))

theorem good_spec (f : Anchor v d p β Q b) (n : ℕ) :
    evalFormula v (good d p n) ↔ Control d β Q b n := by
  unfold good
  simp only [evalFormula,both_spec,le_spec,eq_spec,powTerm_val,val_times,number,Term.val,
    Int.cast_one,Int.cast_natCast]
  constructor
  · intro h x δ hx hd hs hf
    exact h ⟨x,δ,δ^n,hx,hd,hs,rfl,(farTest_spec f x hd (pow_pos hd n)).mpr hf⟩
  · rintro hc ⟨x,δ,y,hx,hd,hs,hy,hf⟩
    change y = δ^n at hy
    subst y
    exact hc x δ hx hd hs ((farTest_spec f x hd (pow_pos hd n)).mp hf)

theorem good_eventually (f : Anchor v d p β Q b) :
    ∀ᶠ n in atTop, evalFormula v (good d p n) := by
  have h (x δ : ℝ) (hd : 0 < δ) := far_limit f.presented f.dom x δ hd
  obtain ⟨N,hN⟩ := modulus v (farTest d p) (fun x δ hd => by
    obtain ⟨r,hr,h'⟩ := h x δ hd
    exact ⟨r,hr,fun y hy hl hv => h' y hy hl ((farTest_spec f x hd hy).mp hv)⟩)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (good_spec f n).mpr
  intro x δ hx hd hs hf
  exact hN n hn x δ hx hd hs ((farTest_spec f x hd (pow_pos hd n)).mpr hf)

end Row31.Ladder
end
