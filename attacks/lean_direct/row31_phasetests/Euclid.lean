import row31_phasetests.Division

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable {v : ℕ → ℝ} {p q : Poly} {a : Frac}

lemma zero_eval (ha : Valid v a) (k : Bool → QF) :
    (zero a k).eval v = (k (decide (a.val v = 0))).eval v := by
  rw [zero,branch_eval]
  by_cases hz : a.num.val v = 0
  · simp [Frac.val,hz,signOf]
  · have hn : a.val v ≠ 0 := div_ne_zero hz ha
    have he : signOf (a.num.val v) ≠ 1 := by unfold signOf; split_ifs <;> decide
    simp [hn,beq_eq_false_iff_ne.mpr he]

lemma interp_snoc (p : Poly) (ha : a.val v = 0) :
    interp v (p ++ [a]) = interp v p := by
  induction p <;> simp [interp, *]

lemma trim_rev_valid (hp : Regular v p) (k : Poly → QF) :
    ∃ t, Regular v t ∧ t.length ≤ p.length ∧ interp v t = interp v p.reverse ∧
      (∀ x, t.getLast? = some x → x.val v ≠ 0) ∧ (trimRev p k).eval v = (k t).eval v := by
  induction p with
  | nil => exact ⟨[],hp,le_rfl,rfl,by simp,rfl⟩
  | cons a p ih =>
    have ha := hp a List.mem_cons_self
    have ee : trimRev (a::p) k =
        zero a (fun b => if b then trimRev p k else k (a::p).reverse) := by
      rw [trimRev]
      apply congrArg (zero a)
      funext b
      cases b <;> rfl
    rw [ee,zero_eval ha]
    by_cases hz : a.val v = 0
    · obtain ⟨t,ht,hl,he,hn,hk⟩ := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      exact ⟨t,ht,le_trans hl (by simp),by rw [List.reverse_cons,interp_snoc _ hz,he],hn,
        by simpa [hz] using hk⟩
    · exact ⟨(a::p).reverse,fun x hx => hp x (List.mem_reverse.mp hx),by simp,rfl,
        by simp [hz],by simp [hz]⟩

structure Normal (v : ℕ → ℝ) (p t : Poly) : Prop where
  len : t.length ≤ p.length
  lead : t ≠ [] → UnitLead v t
  units : ∃ c d : ℝ[X], c*d = 1 ∧ interp v t = c * interp v p

lemma Normal.reverse {t : Poly} (h : Normal v p t) : ∃ d, interp v p = d * interp v t := by
  obtain ⟨c,d,he,ht⟩ := h.units
  exact ⟨d,by rw [ht,← mul_assoc,mul_comm d,he,one_mul]⟩

lemma Normal.of_ne {t : Poly} (h : Normal v p t) (hn : interp v p ≠ 0) :
    UnitLead v t := by
  apply h.lead
  obtain ⟨d,hd⟩ := h.reverse
  intro he
  exact hn (by simpa [he,interp] using hd)

lemma monic_spec (hp : Regular v p) (k : Poly → QF) :
    ∃ t, Normal v p t ∧ (monic p k).eval v = (k t).eval v := by
  let f := fun t : Poly => match t.getLast? with
    | none => k []
    | some x => k (scale (finv x) t)
  obtain ⟨t,ht,hl,he,hn,hk⟩ := trim_rev_valid
    (p := p.reverse) (v := v) (fun x hx => hp _ (List.mem_reverse.mp hx)) f
  rw [List.length_reverse] at hl
  rw [List.reverse_reverse] at he
  have eq : monic p k = trimRev p.reverse f := by
    unfold monic trim
    apply congrArg (trimRev p.reverse)
    funext x
    dsimp only [f]
    cases x.getLast? <;> rfl
  rw [eq,hk]
  cases hx : t.getLast? with
  | none =>
    have h := List.getLast?_eq_none_iff.mp hx
    refine ⟨[],⟨by simp,by simp,1,1,by simp,by rw [← he,h,one_mul]⟩,by simp [f,hx]⟩
  | some a =>
    have ha := hn a hx
    have hd := valid_inv ha
    have hu : C ((a.val v)⁻¹) * C (a.val v) = (1 : ℝ[X]) := by
      rw [← map_mul,inv_mul_cancel₀ ha,map_one]
    refine ⟨scale (finv a) t,⟨by simpa [scale] using hl,?_,C ((a.val v)⁻¹),C (a.val v),
      hu,by rw [interp_scale,val_inv,he]⟩,by simp [f,hx]⟩
    intro h
    refine ⟨ht.scale hd,List.length_pos_iff.mpr h,?_⟩
    have hlc : coeff t (t.length-1) = a := by
      rw [coeff,← List.getLast?_eq_getElem?,hx]; rfl
    rw [interp_scale,val_inv,coeff_C_mul,
      show (scale (finv a) t).length = t.length from List.length_map _,interp_coeff,hlc,
      inv_mul_cancel₀ ha]

structure Bezout (P Q G : ℝ[X]) : Prop where
  left : G ∣ P
  right : G ∣ Q
  cert : ∃ a b, G = a * P + b * Q

lemma Bezout.step {P Q T R L G : ℝ[X]} (h : Bezout T R G)
    (hc : ∃ c, T = c * Q) (hd : ∃ d, Q = d * T) (hr : R + T * L = P) : Bezout P Q G := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,hd⟩ := hd
  refine ⟨hr ▸ dvd_add h.right (dvd_mul_of_dvd_left h.left L),
    hd ▸ dvd_mul_of_dvd_right h.left d,?_⟩
  obtain ⟨x,y,hxy⟩ := h.cert
  refine ⟨y,(x-y*L)*c,?_⟩
  rw [hxy,← hr,hc]
  ring

lemma finish_gcd (hp : Regular v p) (hn : interp v p ≠ 0) (hz : interp v q = 0)
    (k : Poly → QF) : ∃ g, UnitLead v g ∧ Bezout (interp v p) (interp v q) (interp v g) ∧
      (monic p k).eval v = (k g).eval v := by
  obtain ⟨g,hg,hk⟩ := monic_spec hp k
  obtain ⟨c,_,_,hc⟩ := hg.units
  obtain ⟨d,hd⟩ := hg.reverse
  exact ⟨g,hg.of_ne hn,⟨⟨d,hd.trans (mul_comm _ _)⟩,by rw [hz]; exact dvd_zero _,
    c,0,by rw [zero_mul,add_zero,hc]⟩,hk⟩

theorem gcd_spec (n : ℕ) (hp : Regular v p) (hn : interp v p ≠ 0) (hq : Regular v q)
    (hl : q.length ≤ n) (k : Poly → QF) :
    ∃ g, UnitLead v g ∧ Bezout (interp v p) (interp v q) (interp v g) ∧
      (gcd n p q k).eval v = (k g).eval v := by
  induction n generalizing p q with
  | zero =>
    have he : q = [] := List.length_eq_zero_iff.mp (by omega)
    rw [gcd]
    exact finish_gcd hp hn (by rw [he,interp]) k
  | succ n ih =>
    let f := fun t : Poly => if t.isEmpty then monic p k else gcd n t (divide p t).2 k
    have eq : gcd (n+1) p q k = monic q f := by
      rw [gcd]
      apply congrArg (monic q)
      funext t
      dsimp only [f]
      split <;> rfl
    obtain ⟨t,ht,hk⟩ := monic_spec hq f
    rw [eq,hk]
    by_cases he : t = []
    · obtain ⟨d,hd⟩ := ht.reverse
      have hz : interp v q = 0 := by simpa [he,interp] using hd
      simpa only [f,he,List.isEmpty_nil,↓reduceIte] using finish_gcd hp hn hz k
    · have hm := ht.lead he
      have hdiv := divide_spec hp hm
      have hlen := ht.len
      have hs := hdiv.shorter
      obtain ⟨g,hg,hb,hkg⟩ := ih hm.reg hm.monic.ne_zero hdiv.rem (by omega)
      obtain ⟨c,_,_,hc⟩ := ht.units
      exact ⟨g,hg,hb.step ⟨c,hc⟩ ht.reverse hdiv.identity,
        by simpa only [f,List.isEmpty_eq_false_iff.mpr he,Bool.false_eq_true,↓reduceIte] using hkg⟩

end Row31.Hermite.Sym
end
