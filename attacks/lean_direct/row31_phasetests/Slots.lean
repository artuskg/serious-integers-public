import row31_phasetests.Scope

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

lemma both_spec (v : ℕ → ℝ) (a b : Formula) :
    evalFormula v (both a b) ↔ evalFormula v a ∧ evalFormula v b := Iff.rfl
lemma either_spec (v : ℕ → ℝ) (a b : Formula) :
    evalFormula v (either a b) ↔ evalFormula v a ∨ evalFormula v b := by
  simp [either,evalFormula]; tauto
lemma lt_spec (v : ℕ → ℝ) (a b : Term) :
    evalFormula v (lt a b) ↔ a.val v < b.val v := by
  simp [lt,evalFormula,sub,val_plus,val_minus,← sub_eq_add_neg]
lemma le_spec (v : ℕ → ℝ) (a b : Term) :
    evalFormula v (le a b) ↔ a.val v ≤ b.val v := by
  simp [le,evalFormula,sub,val_plus,val_minus,← sub_eq_add_neg]
lemma nz_spec (v : ℕ → ℝ) (a : Z) : evalFormula v (nz a) ↔ decode v a ≠ 0 := by
  rw [nz,evalFormula,norm_val,sq_pos_iff,norm_ne_zero_iff]
lemma sum_val (v : ℕ → ℝ) (l : List Z) :
    decode v (sum l) = (l.map (decode v)).sum := by
  induction l with
  | nil => simp [sum,real_val,Term.val]
  | cons a l ih => rw [show sum (a::l) = add a (sum l) from rfl,add_val,ih]; rfl

lemma total_val (v : ℕ → ℝ) (l : List Term) :
    (total l).val v = (l.map (Term.val v)).sum := by
  induction l with
  | nil => simp [total,Term.val]
  | cons a l ih => rw [show total (a::l) = plus a (total l) from rfl,val_plus,ih]; rfl

lemma shift_pair (h : ∀ i, u (off+i) = v i) (n : ℕ) :
    decode u (pair (off+n)) = decode v (pair n) := by
  simp [pair,decode,Term.val,Nat.add_assoc,h]
lemma shift_base (h : ∀ i, u (off+i) = v i) (k i : ℕ) :
    decode u (base k off i) = decode v (base k 0 i) := by
  simp only [base,Nat.zero_add,Nat.add_assoc,shift_pair h]
lemma shift_coeff (h : ∀ i, u (off+i) = v i) (k : ℕ) (p : Pattern) (i j : ℕ) :
    decode u (coeff k off p i j) = decode v (coeff k 0 p i j) := by
  unfold coeff
  split
  · simp only [Nat.zero_add,Nat.add_assoc,shift_pair h]
  · simp [real_val,Term.val]

def build : ℕ → (ℕ → ℂ) → ℂ[X]
  | 0, _ => 0
  | n+1, c => C (c 0) + X * build n (fun i => c (i+1))

lemma build_coeff (n : ℕ) (c : ℕ → ℂ) (i : ℕ) :
    (build n c).coeff i = if i < n then c i else 0 := by
  induction n generalizing i c with
  | zero => simp [build]
  | succ n ih =>
    cases i <;> simp [build,coeff_X_mul,ih]

lemma horner (u : ℕ → ℝ) (x : Term) (n : ℕ) (c : ℕ → Z) :
    decode u ((List.range n).foldr (fun j z => add (c j) (mul (real x) z)) (real (.lit 0))) =
    (build n (fun i => decode u (c i))).eval ((x.val u : ℝ) : ℂ) := by
  induction n generalizing c with
  | zero => simp [build,real_val,Term.val]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.foldr_cons,List.foldr_map,add_val,mul_val,real_val,
      ih (fun i => c (i+1)),build,eval_add,eval_C,eval_mul,eval_X]

/-- All coefficients are read, including the implicit zero extension. -/
structure ArraySpec (v : ℕ → ℝ) (k : ℕ) (p : Pattern)
    (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop where
  len : p.length = s
  bases : ∀ i : Fin s, decode v (base k 0 i) = β i
  coeffs : ∀ (i : Fin s) (j : ℕ), decode v (coeff k 0 p i j) = (Q i).coeff j

def unpack (v : ℕ → ℝ) (k : ℕ) (p : Pattern) (i : Fin p.length) :=
  build (deg p i+1) (fun j => decode v (coeff k 0 p i j))

lemma unpack_spec (v : ℕ → ℝ) (k : ℕ) (p : Pattern) :
    ArraySpec v k p (fun i : Fin p.length => decode v (base k 0 i)) (unpack v k p) := by
  refine ⟨rfl,fun _ => rfl,fun i j => ?_⟩
  rw [unpack,build_coeff]
  by_cases hj : j ≤ deg p i
  · simp [hj]
  · simp [hj,coeff,real_val,Term.val]

lemma ArraySpec.bound (a : ArraySpec v k p β Q) (i : Fin s) :
    (Q i).natDegree ≤ deg p i := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [← a.coeffs]
  simp [coeff,hj.not_ge,real_val,Term.val]

lemma ArraySpec.eval (a : ArraySpec v k p β Q) (h : ∀ i, u (off+i) = v i)
    (i : Fin s) (x : Term) : decode u (poly k off p i x) = (Q i).eval ((x.val u : ℝ) : ℂ) := by
  rw [poly,horner]
  congr 1
  ext j
  rw [build_coeff,shift_coeff h,a.coeffs]
  split
  · rfl
  next hj => exact (coeff_eq_zero_of_natDegree_lt ((a.bound i).trans_lt (by omega))).symm

lemma ArraySpec.samples (a : ArraySpec v k p β Q) (m : ℕ) :
    decode v (sum ((idx p).map fun i => mul (poly k 0 p i (number m)) (power (base k 0 i) m))) =
      expPolySum β Q m := by
  rw [sum_val,List.map_map,idx,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range,a.len,Finset.sum_range,expPolySum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_val,power_val,a.bases,a.eval (off := 0) (u := v)
    (fun i => by simp),number,Term.val]

lemma dom_bound {i : ℕ} (hi : i ∈ dom p) : i < p.length :=
  List.mem_range.mp (List.mem_filter.mp hi).1

lemma profile_deg (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (i : Fin s) :
    deg (profile β Q) i = (Q i).natDegree := by
  simp [deg,profile,i.isLt]

lemma dom_nodup (p : Pattern) : (dom p).Nodup := List.nodup_range.filter _

lemma fold_bound (p : Pattern) (l : List ℕ) (m r : ℕ) :
    l.foldl (fun b i => max b (deg p i)) m ≤ r ↔ m ≤ r ∧ ∀ i ∈ l, deg p i ≤ r := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih => simp [ih,and_assoc]

lemma profile_top (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) :
    top (profile β Q) = dominantDegree β Q := by
  apply le_antisymm
  · rw [top,fold_bound]
    refine ⟨Nat.zero_le _,fun i hi => ?_⟩
    let j : Fin s := ⟨i,by simpa [profile] using dom_bound hi⟩
    exact (profile_deg β Q j).trans_le (Finset.le_sup (f := fun a => (Q a).natDegree)
      ((profile_dom β Q j).mp hi))
  · rw [dominantDegree,Finset.sup_le_iff]
    intro i hi
    rw [← profile_deg β Q i]
    exact ((fold_bound _ _ _ _).mp (show top (profile β Q) ≤ top (profile β Q) from le_rfl)).2
      i ((profile_dom β Q i).mpr hi)

end Row31.Phase.Encode
end
