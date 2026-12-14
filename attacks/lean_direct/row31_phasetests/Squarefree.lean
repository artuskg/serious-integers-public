import row31_phasetests.Euclid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable {v : ℕ → ℝ} {p q t : Poly}

lemma Bezout.reduce {P G U T : ℝ[X]} (h : Bezout P (derivative P) G)
    (hn : P ≠ 0) (he : P = G * U) (ht : T.Monic)
    (hu : ∃ c d, c * d = (1 : ℝ[X]) ∧ T = c * U) : Reduced P T := by
  obtain ⟨c,d,hcd,rfl⟩ := hu
  obtain ⟨q,hq⟩ := h.right
  have hg : G ≠ 0 := left_ne_zero_of_mul (he ▸ hn : G * U ≠ 0)
  obtain ⟨a,b,hab⟩ := h.cert
  have hh : a * U + b * q = 1 := by
    apply mul_left_cancel₀ hg
    calc
      _ = a * (G * U) + b * (G * q) := by ring
      _ = _ := by rw [← he,← hq,← hab,mul_one]
  refine ⟨ht,G*d,c*q,?_,?_,a*d,b*d,?_⟩
  · calc
      _ = G * U * (c*d) := by rw [hcd,mul_one,he]
      _ = _ := by ring
  · calc
      _ = G * q * (c*d) := by rw [hcd,mul_one,hq]
      _ = _ := by ring
  · calc
      _ = (a * U + b * q) * (c*d) := by ring
      _ = 1 := by rw [hh,hcd,one_mul]

theorem squarefree_spec (hp : Plain v p) (hn : read v p ≠ 0) (k : Poly → QF) :
    ∃ t, UnitLead v t ∧ Reduced (read v p) (interp v t) ∧
      (squarefree p k).eval v = (k t).eval v := by
  let f := fun u : Poly => gcd (u.length+1) u (deriv u) (fun g => monic (divide u g).1 k)
  obtain ⟨u,ht,he,heval⟩ := trim_spec v p hp f
  have hu := ht.1.regular
  have hdu := (plain_deriv v ht.1).regular
  have hu' := ht.1.interp_eq.trans he
  have hn' : interp v u ≠ 0 := hu'.trans_ne hn
  obtain ⟨g,hg,hb,heg⟩ := gcd_spec (u.length+1) hu hn' hdu
    (by simp [deriv]; omega) (fun g => monic (divide u g).1 k)
  rw [(plain_deriv v ht.1).interp_eq,read_deriv,he,hu'] at hb
  have hdiv := divide_spec hu hg
  have hr : interp v (divide u g).2 = 0 := by
    rw [← (divide_eq hu hg).2,hu']
    exact (modByMonic_eq_zero_iff_dvd hg.monic).mpr hb.left
  have hprod := hdiv.identity
  rw [hr,zero_add,hu'] at hprod
  have hne := right_ne_zero_of_mul (hprod.trans_ne hn)
  obtain ⟨t,ht',het⟩ := monic_spec hdiv.quot k
  have hl := ht'.of_ne hne
  exact ⟨t,hl,hb.reduce hn hprod.symm hl.monic ht'.units,heval.trans (heg.trans het)⟩

lemma fold_sum (xs : List ℕ) (f : ℕ → Frac) (h : ∀ i, Valid v (f i))
    (a : Frac) (ha : Valid v a) :
    Valid v (xs.foldl (fun b i => fadd b (f i)) a) ∧
    (xs.foldl (fun b i => fadd b (f i)) a).val v = a.val v + (xs.map (fun i => (f i).val v)).sum := by
  induction xs generalizing a with
  | nil => simp [ha]
  | cons i xs ih =>
    obtain ⟨hb,he⟩ := ih _ (ha.add (h i))
    exact ⟨hb,by rw [List.foldl_cons,he,val_add ha (h i),add_assoc,List.map_cons,List.sum_cons]⟩

theorem trace_spec (ht : UnitLead v t) (hp : Regular v p) :
    Valid v (trace t p) ∧ (trace t p).val v =
      Algebra.trace ℝ (AdjoinRoot (interp v t)) (AdjoinRoot.mk (interp v t) (interp v p)) := by
  let f := fun k => coeff (divide (shift p k) t).2 k
  have hv (i : ℕ) : Valid v (f i) := (divide_spec (hp.shift i) ht).rem.coeff _
  obtain ⟨hr,he⟩ := fold_sum (List.range (t.length-1)) f hv _ (valid_scalar v 0)
  refine ⟨hr,?_⟩
  unfold trace
  dsimp only [f] at he
  rw [he,val_scalar,Int.cast_zero,zero_add,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range,trace_columns ht.monic,← Finset.sum_range (fun k =>
      (interp v p * X^k %ₘ interp v t).coeff k),ht.natDegree]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← interp_shift,(divide_eq (hp.shift i) ht).2,interp_coeff]

end Row31.Hermite.Sym
end
