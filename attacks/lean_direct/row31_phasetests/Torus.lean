import row31_phasetests.Compile

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

noncomputable section
namespace Row31.Phase.Encode
open Row31.Hermite
open scoped ComplexConjugate

variable (v : ℕ → ℝ)

def decode (a : Z) : ℂ := ⟨a.1.val v,a.2.val v⟩

lemma real_val (x : Term) : decode v (real x) = ((x.val v : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [decode,real,Term.val]
lemma one_val : decode v one = 1 := by simp [one,real_val,Term.val]
lemma bar_val (a : Z) : decode v (bar a) = conj (decode v a) := by
  apply Complex.ext <;> simp [decode,bar,val_minus]
lemma add_val (a b : Z) : decode v (add a b) = decode v a + decode v b := by
  apply Complex.ext <;> simp [decode,add,val_plus]
lemma mul_val (a b : Z) : decode v (mul a b) = decode v a * decode v b := by
  apply Complex.ext <;> simp [decode,mul,sub,val_plus,val_times,val_minus,sub_eq_add_neg]
lemma power_val (a : Z) (n : ℕ) : decode v (power a n) = decode v a ^ n := by
  induction n with
  | zero => exact (one_val v).trans (pow_zero _).symm
  | succ n ih =>
    change decode v (mul a (power a n)) = _
    rw [mul_val,ih,pow_succ']
lemma zpower_val (a : Z) (ha : ‖decode v a‖ = 1) (e : ℤ) :
    decode v (zpower a e) = decode v a ^ e := by
  rw [zpower,power_val]
  cases e with
  | ofNat n => simp [not_lt.mpr (Int.natCast_nonneg n)]
  | negSucc n => simp [bar_val,← Complex.inv_eq_conj ha,zpow_negSucc]

lemma product_val (xs : List Z) :
    decode v (product xs) = (xs.map (decode v)).prod := by
  induction xs with
  | nil => simpa [product] using one_val v
  | cons a xs ih => rw [show product (a::xs) = mul a (product xs) from rfl,mul_val,ih]; rfl

lemma eq_spec (a b : Term) : evalFormula v (eq a b) ↔ a.val v = b.val v := by
  simp [eq,evalFormula,sub,val_plus,val_minus,← sub_eq_add_neg,sub_eq_zero]
lemma equal_spec (a b : Z) : evalFormula v (equal a b) ↔ decode v a = decode v b := by
  rw [equal,both,evalFormula,eq_spec,eq_spec]
  exact ⟨fun h => Complex.ext h.1 h.2,fun h => ⟨congrArg Complex.re h,congrArg Complex.im h⟩⟩
lemma norm_val (a : Z) : (norm2 a).val v = ‖decode v a‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [norm2,val_plus,val_times,decode]
lemma unit_spec (a : Z) : evalFormula v (eq (norm2 a) (.lit 1)) ↔ ‖decode v a‖ = 1 := by
  rw [eq_spec,norm_val,Term.val,Int.cast_one]
  constructor
  · intro h; nlinarith [norm_nonneg (decode v a)]
  · intro h; rw [h,one_pow]
lemma implies_spec (p q : Formula) : evalFormula v (implies p q) ↔
    (evalFormula v p → evalFormula v q) := by simp [implies,evalFormula]
lemma all_spec {α : Type} (l : List α) (f : α → Formula) :
    evalFormula v (allOf l f) ↔ ∀ i ∈ l, evalFormula v (f i) := by
  induction l with
  | nil => simp [allOf,ok,evalFormula,Term.val]
  | cons a l ih =>
    change evalFormula v (.conj (f a) (allOf l f)) ↔ _
    rw [evalFormula,ih,List.forall_mem_cons]
lemma some_spec {α : Type} (l : List α) (f : α → Formula) :
    evalFormula v (someOf l f) ↔ ∃ i ∈ l, evalFormula v (f i) := by
  induction l with
  | nil => simp [someOf,fail,evalFormula,Term.val]
  | cons a l ih =>
    change evalFormula v (either (f a) (someOf l f)) ↔ _
    simp only [either,evalFormula,ih,List.mem_cons]
    grind

theorem vectors_spec (B n : ℕ) (xs : List ℤ) :
    xs ∈ vectors B n ↔ xs.length = n ∧ ∀ x ∈ xs, |x| ≤ (B : ℤ) := by
  induction n generalizing xs with
  | zero => simp [vectors]; grind
  | succ n ih =>
    cases xs with
    | nil => simp [vectors]
    | cons x xs =>
      simp only [vectors,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,List.forall_mem_cons,abs_le,Int.ofNat_eq_natCast]
      constructor
      · rintro ⟨j,hj,_,he,hx,rfl⟩
        obtain ⟨hl,hb⟩ := (ih _).mp he
        exact ⟨hl,by omega,fun a ha => abs_le.mp (hb a ha)⟩
      · rintro ⟨hl,hx,hb⟩
        exact ⟨(x+B).toNat,by omega,xs,(ih _).mpr ⟨hl,fun a ha => abs_le.mpr (hb a ha)⟩,
          by omega,rfl⟩

lemma box_vectors (B n : ℕ) (xs : List ℤ) :
    xs ∈ vectors B n ↔ ∃ e : Fin n → ℤ, Walk.box e B ∧ xs = List.ofFn e := by
  rw [vectors_spec]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨xs.get,fun i => h _ (List.get_mem xs i),(List.ofFn_get _).symm⟩
  · rintro ⟨e,he,rfl⟩
    refine ⟨List.length_ofFn,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact he i

lemma mono_val (p : Pattern) (z : ℕ → Z)
    (hz : ∀ i : Fin p.length, ‖decode v (z i)‖ = 1) (e : Fin p.length → ℤ) :
    decode v (mono p z (List.ofFn e)) = Walk.mono (fun i => decode v (z i)) e := by
  rw [mono,product_val,List.map_map,idx,← List.prod_toFinset _ List.nodup_range,
    List.toFinset_range,Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply,zpower_val v _ (hz i),List.getElem?_ofFn,i.isLt,↓reduceDIte,
    Option.getD_some]

/-- The finite list of exponent implications in the actual compiler reflects
the entire unsaturated relation condition, including negative exponents. -/
theorem torus_spec (d : Datum) (p : Pattern) (off : ℕ)
    (z : Fin p.length → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (he : ∀ i : Fin p.length, decode v (if (i : ℕ) ∈ dom p then
      mul (base d.1.1.length off i) (real (.var (off+1))) else one) = z i) :
    evalFormula v (torus d p off) ↔ Admissible z (radius d p.length) (fun i => decode v (w i)) := by
  let a (i : ℕ) := if i ∈ dom p then
    mul (base d.1.1.length off i) (real (.var (off+1))) else one
  have hu (i : Fin p.length) : ‖decode v (a i)‖ = 1 := (congrArg norm (he i)).trans (hz i)
  have hu' : (fun i : Fin p.length => decode v (a i)) = z := funext he
  have hu₀ : evalFormula v (allOf (idx p) fun i => eq (norm2 (w i)) (.lit 1)) ↔
      ∀ i : Fin p.length, ‖decode v (w i)‖ = 1 := by
    simp only [idx,all_spec,List.mem_range,unit_spec]
    exact ⟨fun h i => h _ i.isLt,fun h i hi => h ⟨i,hi⟩⟩
  unfold torus
  rw [both,evalFormula,hu₀,all_spec,Admissible]
  refine and_congr_right fun hw => ?_
  constructor
  · intro h e hb
    have h' := h (List.ofFn e) ((box_vectors _ _ _).mpr ⟨e,hb,rfl⟩)
    rw [implies_spec,equal_spec,equal_spec,one_val,mono_val v p a hu,hu',mono_val v p w hw] at h'
    exact h'
  · intro h xs hxs
    obtain ⟨e,hb,rfl⟩ := (box_vectors _ _ _).mp hxs
    rw [implies_spec,equal_spec,equal_spec,one_val,mono_val v p a hu,hu',mono_val v p w hw]
    exact h e hb

end Row31.Phase.Encode
end
