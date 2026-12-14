import row31_phasetests.Fractions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable {v : ℕ → ℝ} {p q : Poly}

/-- The last slot cancels even when the dividend is padded with zeros. -/
lemma cancel_slot (hp : Regular v p) (hq : UnitLead v q) (hle : q.length ≤ p.length) :
    let a := coeff p (p.length - 1)
    let e := p.length - q.length
    let r := (add p (scale (fneg a) (shift q e))).take (p.length-1)
    Regular v r ∧ r.length ≤ p.length-1 ∧
      interp v r = interp v p - interp v q * (C (a.val v) * X^e) := by
  intro a e r
  let u := add p (scale (fneg a) (shift q e))
  have hq₀ := hq.pos
  have ha : Valid v a := hp.coeff _
  have hb := (hq.reg.shift e).scale ha.neg
  have hu : Regular v u := hp.add hb
  have len : u.length = p.length := by simp only [u,add,List.length_map,List.length_range,
    scale,shift,List.length_append,List.length_replicate,e]; omega
  have hu' : interp v u = interp v p + C (-(a.val v)) * (interp v q * X^e) := by
    unfold u
    rw [interp_add hp hb,interp_scale,val_neg,interp_shift]
  have he : interp v r = interp v u := by
    apply interp_take (p := u)
    intro i hi
    by_cases h : p.length ≤ i
    · exact interp_high v u (len.trans_le h)
    have h₁ : i = p.length - 1 := by omega
    have h₂ : e ≤ i := by unfold e; omega
    have h₃ : i - e = q.length - 1 := by unfold e; omega
    rw [hu',Polynomial.coeff_add,coeff_C_mul,coeff_mul_X_pow']
    simp only [h₂,↓reduceIte,h₃,hq.head,mul_one]
    rw [h₁,interp_coeff,add_neg_cancel]
  refine ⟨fun x hx => hu x (List.mem_of_mem_take hx),List.length_take_le _ _,?_⟩
  rw [he,hu',map_neg]
  ring

structure Division (v : ℕ → ℝ) (p q : Poly) (out : Poly × Poly) : Prop where
  quot : Regular v out.1
  rem : Regular v out.2
  shorter : out.2.length < q.length
  identity : interp v out.2 + interp v q * interp v out.1 = interp v p

lemma short_division (hp : Regular v p) (h : p.length < q.length) :
    Division v p q ([],p) := by
  exact ⟨by simp [Regular],hp,h,by simp [interp]⟩

theorem divAux_spec (hq : UnitLead v q) (n : ℕ) (hp : Regular v p) (hn : p.length ≤ n) :
    Division v p q (divAux q n p) := by
  have hq₀ := hq.pos
  induction n generalizing p with
  | zero =>
    rw [divAux]
    exact short_division hp (by omega)
  | succ n ih =>
    rw [divAux]
    split
    · exact short_division hp (by omega)
    next h =>
      let a := coeff p (p.length-1)
      let e := p.length - q.length
      let r := (add p (scale (fneg a) (shift q e))).take (p.length-1)
      obtain ⟨hr,hl,he⟩ := cancel_slot hp hq (by omega)
      have hh := ih (p := r) hr (hl.trans (by omega))
      have ha : Regular v [a] := by
        intro x hx
        rw [List.mem_singleton.mp hx]
        exact hp.coeff _
      refine ⟨(ha.shift e).add hh.quot,hh.rem,hh.shorter,?_⟩
      change interp v (divAux q n r).2 +
        interp v q * interp v (add (shift [a] e) (divAux q n r).1) = _
      rw [interp_add (ha.shift e) hh.quot,interp_shift,
        show interp v [a] = C (a.val v) by simp [interp]]
      have ht : interp v r = interp v p - interp v q * (C (a.val v) * X^e) := he
      linear_combination hh.identity + ht

theorem divide_spec (hp : Regular v p) (hq : UnitLead v q) : Division v p q (divide p q) :=
  divAux_spec hq _ hp le_rfl

lemma Division.strict {out : Poly × Poly} (h : Division v p q out) (hq : UnitLead v q) :
    (interp v out.2).degree < (interp v q).degree := by
  rw [hq.degree,degree_lt_iff_coeff_zero]
  have hl := h.shorter
  exact fun i hi => interp_high v _ (by omega)

theorem divide_eq (hp : Regular v p) (hq : UnitLead v q) :
    interp v p /ₘ interp v q = interp v (divide p q).1 ∧
    interp v p %ₘ interp v q = interp v (divide p q).2 := by
  have h := divide_spec hp hq
  exact div_modByMonic_unique _ _ hq.monic ⟨h.identity,h.strict hq⟩

end Row31.Hermite.Sym
end
