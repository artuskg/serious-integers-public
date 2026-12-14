import row31_phasetests.Moments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable (v : ℕ → ℝ)

/-- Up to the squarefree step, all coefficients have unit denominator. -/
def Plain (p : Poly) : Prop := ∀ x ∈ p, x.den.val v = 1
def read : Poly → ℝ[X]
  | [] => 0
  | a::p => C (a.num.val v) + X * read p

@[simp] lemma scalar_num (n : ℤ) : (scalar n).num.val v = (n : ℝ) := rfl
@[simp] lemma scalar_den (n : ℤ) : (scalar n).den.val v = 1 := by simp [scalar,Term.val]

lemma read_coeff (p : Poly) (i : ℕ) : (read v p).coeff i = (coeff p i).num.val v := by
  induction p generalizing i with
  | nil => simp [read,coeff]
  | cons a p ih =>
    cases i with
    | zero => simp [read,coeff]
    | succ i => simp [read,coeff_X_mul,ih,coeff]

lemma coeff_den {p : Poly} (hp : Plain v p) (i : ℕ) : (coeff p i).den.val v = 1 := by
  unfold coeff
  by_cases hi : i < p.length
  · simp only [List.getElem?_eq_getElem hi,Option.getD_some]
    exact hp _ (List.getElem_mem hi)
  · simp [List.getElem?_eq_none (not_lt.mp hi)]

lemma add_coeff (p q : Poly) (i : ℕ) (hi : i < max p.length q.length) :
    coeff (add p q) i = fadd (coeff p i) (coeff q i) := by
  unfold add
  simp [coeff,hi]

lemma plain_add {p q : Poly} (hp : Plain v p) (hq : Plain v q) : Plain v (add p q) := by
  intro a h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  simp [fadd,val_times,coeff_den v hp,coeff_den v hq]

lemma read_add {p q : Poly} (hp : Plain v p) (hq : Plain v q) :
    read v (add p q) = read v p + read v q := by
  ext i
  rw [Polynomial.coeff_add, read_coeff, read_coeff, read_coeff]
  by_cases hi : i < max p.length q.length
  · rw [add_coeff _ _ _ hi]
    simp [fadd,val_times,val_plus,coeff_den v hp,coeff_den v hq]
  · obtain ⟨hp',hq'⟩ := max_le_iff.mp (not_lt.mp hi)
    have ha : (add p q).length ≤ i := by simpa [add] using not_lt.mp hi
    simp [coeff,List.getElem?_eq_none hp',List.getElem?_eq_none hq',List.getElem?_eq_none ha]

lemma plain_scale {p : Poly} {a : Frac} (hp : Plain v p) (ha : a.den.val v = 1) :
    Plain v (scale a p) := by
  intro b h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  simp [fmul,val_times,ha,hp j hj]

lemma read_scale (a : Frac) (p : Poly) : read v (scale a p) = C (a.num.val v) * read v p := by
  induction p with
  | nil => simp [scale,read]
  | cons b p ih =>
    rw [show scale a (b::p) = fmul a b :: scale a p from rfl,read,read,ih]
    simp only [fmul,val_times,map_mul]
    ring

lemma plain_mul {p q : Poly} (hp : Plain v p) (hq : Plain v q) : Plain v (mul p q) := by
  induction p with
  | nil => simp [Plain,mul]
  | cons a p ih =>
    simp only [Plain,List.forall_mem_cons] at hp
    apply plain_add v (plain_scale v hq hp.1)
    simp only [Plain,List.forall_mem_cons]
    exact ⟨scalar_den _ _,ih hp.2⟩

lemma read_mul {p q : Poly} (hp : Plain v p) (hq : Plain v q) :
    read v (mul p q) = read v p * read v q := by
  induction p with
  | nil => simp [read,mul]
  | cons a p ih =>
    simp only [Plain,List.forall_mem_cons] at hp
    change read v (add (scale a q) (scalar 0 :: mul p q)) = _
    rw [read_add v (plain_scale v hq hp.1) (by
      simp only [Plain,List.forall_mem_cons]; exact ⟨scalar_den _ _,plain_mul v hp.2 hq⟩),
      read_scale,read,read,ih hp.2]
    simp only [scalar_num,Int.cast_zero,map_zero]
    ring

lemma plain_expand (t : Term) : Plain v (expand t) := by
  induction t with
  | lit n => simp [Plain,expand]
  | var i => cases i <;> simp [Plain,expand,Term.val]
  | neg a ha =>
    intro b hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    exact ha j hj
  | add _ _ ha hb => exact plain_add v ha hb
  | mul _ _ ha hb => exact plain_mul v ha hb

lemma read_neg (p : Poly) : read v (p.map fneg) = -read v p := by
  induction p with
  | nil => simp [read]
  | cons a p ih => simp [read,fneg,val_minus,ih,add_comm]

theorem read_expand (t : Term) (x : ℝ) : (read v (expand t)).eval x =
    t.val (fun i => Nat.casesOn i x v) := by
  induction t with
  | lit n => simp [expand,read,Term.val]
  | var i => cases i <;> simp [expand,read,Term.val]
  | neg a ih => rw [expand,read_neg,eval_neg,ih,Term.val]
  | add a b ha hb => rw [expand,read_add v (plain_expand v a) (plain_expand v b),eval_add,ha,hb,Term.val]
  | mul a b ha hb => rw [expand,read_mul v (plain_expand v a) (plain_expand v b),eval_mul,ha,hb,Term.val]

lemma plain_deriv {p : Poly} (hp : Plain v p) : Plain v (deriv p) := by
  intro a h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  simp [fmul,val_times,coeff_den v hp]

lemma read_deriv (p : Poly) : read v (deriv p) = derivative (read v p) := by
  ext i
  rw [coeff_derivative,read_coeff,read_coeff]
  by_cases hi : i < p.length-1
  · unfold deriv
    simp [coeff, hi, fmul, val_times, mul_comm]
  · have ha : (deriv p).length ≤ i := by simpa [deriv] using not_lt.mp hi
    have hb : p.length ≤ i+1 := by omega
    simp [coeff,List.getElem?_eq_none ha,List.getElem?_eq_none hb]

end Row31.Hermite.Sym
end
