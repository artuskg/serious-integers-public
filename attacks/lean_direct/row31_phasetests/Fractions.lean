import row31_phasetests.Recover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable (v : ℕ → ℝ)

def Valid (x : Frac) : Prop := x.den.val v ≠ 0
def Regular (p : Poly) : Prop := ∀ x ∈ p, Valid v x

/-- Horner interpretation after a nontrivial normalization. -/
def interp : Poly → ℝ[X]
  | [] => 0
  | a :: p => C (a.val v) + X * interp p

@[simp] lemma valid_scalar (z : ℤ) : Valid v (scalar z) := by simp [Valid]
@[simp] lemma val_scalar (z : ℤ) : (scalar z).val v = z := by simp [Frac.val]

variable {v} {a b : Frac} {p q : Poly}

lemma Valid.add (ha : Valid v a) (hb : Valid v b) : Valid v (fadd a b) := by
  simp only [Valid,fadd,val_times]
  exact mul_ne_zero ha hb

lemma Valid.mul (ha : Valid v a) (hb : Valid v b) : Valid v (fmul a b) := by
  simp only [Valid,fmul,val_times]
  exact mul_ne_zero ha hb

lemma Valid.neg (ha : Valid v a) : Valid v (fneg a) := ha

lemma valid_inv (ha : a.val v ≠ 0) : Valid v (finv a) :=
  fun h => ha (by simp [Frac.val,show a.num.val v = 0 from h])

lemma val_add (ha : Valid v a) (hb : Valid v b) :
    (fadd a b).val v = a.val v + b.val v := by
  simp only [Frac.val,fadd,val_times,val_plus]
  rw [div_add_div _ _ ha hb]
  ring

@[simp] lemma val_neg (v : ℕ → ℝ) (a : Frac) : (fneg a).val v = -a.val v := by
  simp [Frac.val,fneg,val_minus,neg_div]
@[simp] lemma val_mul (v : ℕ → ℝ) (a b : Frac) :
    (fmul a b).val v = a.val v * b.val v := by
  simp [Frac.val,fmul,val_times,div_mul_div_comm]
@[simp] lemma val_inv (v : ℕ → ℝ) (a : Frac) : (finv a).val v = (a.val v)⁻¹ := by
  simp [Frac.val,finv]

lemma Plain.regular (hp : Plain v p) : Regular v p :=
  fun x hx => (hp x hx).trans_ne one_ne_zero

lemma Regular.coeff (hp : Regular v p) (i : ℕ) : Valid v (coeff p i) := by
  unfold Sym.coeff
  by_cases hi : i < p.length
  · rw [List.getElem?_eq_getElem hi,Option.getD_some]
    exact hp _ (List.getElem_mem hi)
  · simp [List.getElem?_eq_none (not_lt.mp hi)]

lemma Regular.add (hp : Regular v p) (hq : Regular v q) : Regular v (add p q) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact (hp.coeff i).add (hq.coeff i)

lemma Regular.scale (hp : Regular v p) (ha : Valid v a) : Regular v (scale a p) := by
  intro x hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  exact ha.mul (hp b hb)

lemma Regular.shift (hp : Regular v p) (n : ℕ) : Regular v (shift p n) := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact (List.mem_replicate.mp h).2.symm ▸ valid_scalar v 0
  · exact hp x h

lemma interp_coeff (v : ℕ → ℝ) (p : Poly) (i : ℕ) :
    (interp v p).coeff i = (coeff p i).val v := by
  induction p generalizing i with
  | nil => simp [interp,coeff]
  | cons a p ih =>
    cases i with
    | zero => simp [interp,coeff]
    | succ i => simp [interp,coeff_X_mul,ih,coeff]

lemma Plain.interp_eq (hp : Plain v p) : interp v p = read v p := by
  ext i
  rw [interp_coeff,read_coeff,Frac.val,coeff_den v hp,div_one]

lemma interp_add (hp : Regular v p) (hq : Regular v q) :
    interp v (add p q) = interp v p + interp v q := by
  ext i
  rw [Polynomial.coeff_add,interp_coeff,interp_coeff,interp_coeff]
  by_cases h : i < max p.length q.length
  · rw [add_coeff _ _ _ h,val_add (hp.coeff i) (hq.coeff i)]
  · obtain ⟨h₁,h₂⟩ := max_le_iff.mp (not_lt.mp h)
    have h₃ : (add p q).length ≤ i := by simpa [add] using not_lt.mp h
    simp [coeff,List.getElem?_eq_none h₁,List.getElem?_eq_none h₂,List.getElem?_eq_none h₃]

lemma interp_scale (v : ℕ → ℝ) (a : Frac) (p : Poly) :
    interp v (scale a p) = C (a.val v) * interp v p := by
  induction p with
  | nil => simp [scale,interp]
  | cons b p ih =>
    rw [show scale a (b::p) = fmul a b :: scale a p from rfl,interp,interp,ih,val_mul,map_mul]
    ring

lemma interp_shift (v : ℕ → ℝ) (p : Poly) (n : ℕ) :
    interp v (shift p n) = interp v p * X^n := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    rw [show shift p (n+1) = scalar 0 :: shift p n by simp [shift,List.replicate_succ],
      interp,ih,val_scalar,Int.cast_zero,map_zero,pow_succ]
    ring

lemma interp_high (v : ℕ → ℝ) (p : Poly) {i : ℕ} (hi : p.length ≤ i) :
    (interp v p).coeff i = 0 := by
  simp [interp_coeff,coeff,List.getElem?_eq_none hi]

lemma interp_take {n : ℕ} (h : ∀ i, n ≤ i → (interp v p).coeff i = 0) :
    interp v (p.take n) = interp v p := by
  ext i
  by_cases hi : i < n
  · simp only [interp_coeff,coeff,List.getElem?_take_of_lt hi]
  · rw [h i (not_lt.mp hi)]
    apply interp_high
    simp only [List.length_take]; omega

/-- The highest stored coefficient is one, so the divisor has no padding. -/
structure UnitLead (v : ℕ → ℝ) (q : Poly) : Prop where
  reg : Regular v q
  pos : 0 < q.length
  head : (interp v q).coeff (q.length-1) = 1

lemma UnitLead.natDegree (h : UnitLead v q) :
    (interp v q).natDegree = q.length - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (h.head.trans_ne one_ne_zero)
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => interp_high v q (by omega)

lemma UnitLead.monic (h : UnitLead v q) : (interp v q).Monic := by
  rw [Monic,leadingCoeff,h.natDegree,h.head]

lemma UnitLead.degree (h : UnitLead v q) :
    (interp v q).degree = ↑(q.length - 1) := by
  rw [degree_eq_natDegree h.monic.ne_zero,h.natDegree]

end Row31.Hermite.Sym
end
