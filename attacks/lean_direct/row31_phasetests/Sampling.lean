import row31_phasetests.Symbolic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace Row31.Hermite
open Polynomial Filter

/-- In the monic quotient the trace is obtained by taking one coefficient
from each reduced shifted column, as used by the executable matrix code. -/
theorem trace_columns {T : ℝ[X]} (ht : T.Monic) (g : ℝ[X]) :
    Algebra.trace ℝ (AdjoinRoot T) (AdjoinRoot.mk T g) =
      ∑ j : Fin T.natDegree, ((g * X^(j : ℕ)) %ₘ T).coeff (j : ℕ) := by
  rw [Algebra.trace_eq_matrix_trace (AdjoinRoot.powerBasisAux' ht),
    Algebra.leftMulMatrix_apply, Matrix.trace]
  apply Finset.sum_congr rfl
  intro j _
  have h : AdjoinRoot.powerBasisAux' ht j = AdjoinRoot.root T ^ (j : ℕ) :=
    (AdjoinRoot.powerBasis' ht).basis_eq_pow j
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Algebra.coe_lmul_eq_mul,LinearMap.mul_apply',h,
    ← AdjoinRoot.mk_X,← map_pow,← map_mul,AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk]

theorem hermite_matrix {T : ℝ[X]} (ht : T.Monic) (g : ℝ[X]) (i j : ℕ) :
    tracePair T g (AdjoinRoot.root T ^ i) (AdjoinRoot.root T ^ j) =
      ∑ k : Fin T.natDegree, ((g * X^(i+j) * X^(k : ℕ)) %ₘ T).coeff k := by
  rw [tracePair,mul_assoc,← pow_add,← AdjoinRoot.mk_X,← map_pow,← map_mul,trace_columns ht]

variable {q : ℕ}

def pattern (p : Fin q → ℝ[X]) (x : ℝ) : Vec q := fun i => signOf ((p i).eval x)
def rightSigns (p : Fin q → ℝ[X]) : Vec q := fun i => signOf (p i).leadingCoeff
def leftSigns (p : Fin q → ℝ[X]) : Vec q := fun i =>
  signOf ((p i).leadingCoeff * (-1 : ℝ)^(p i).natDegree)

lemma right_sign {p : ℝ[X]} {x : ℝ} (h : p = 0 ∨ ∀ y, p.IsRoot y → y < x) :
    signOf (p.eval x) = signOf p.leadingCoeff := by
  rcases h with rfl|hr
  · simp
  rcases le_total 0 p.leadingCoeff with hp|hp
  · have hx := Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hr hp
    have hn : p.leadingCoeff ≠ 0 := fun hz => by
      rw [leadingCoeff_eq_zero.mp hz,eval_zero] at hx
      exact lt_irrefl _ hx
    simp [signOf,hx.not_gt,hx.ne',hp.not_gt,hn]
  · have hx := Polynomial.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos hr hp
    have hn : p.leadingCoeff ≠ 0 := fun hz => by
      rw [leadingCoeff_eq_zero.mp hz,eval_zero] at hx
      exact lt_irrefl _ hx
    simp [signOf,hx,lt_of_le_of_ne hp hn]

lemma left_sign {p : ℝ[X]} {x : ℝ} (h : p = 0 ∨ ∀ y, p.IsRoot y → x < y) :
    signOf (p.eval x) = signOf (p.leadingCoeff * (-1 : ℝ)^p.natDegree) := by
  have h' : p.comp (-X) = 0 ∨ ∀ y, (p.comp (-X)).IsRoot y → y < -x := by
    rcases h with rfl|hr
    · simp
    right
    intro y hy
    have ht := hr (-y) (by simpa [IsRoot,eval_comp] using hy)
    linarith
  simpa [eval_comp,leadingCoeff_comp (show (-X : ℝ[X]).natDegree ≠ 0 by simp)] using right_sign h'

private lemma same_sign {a b x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (p : ℝ[X]) (h : ∀ z ∈ Set.Ioo a b, ¬p.IsRoot z) :
    signOf (p.eval x) = signOf (p.eval y) := by
  have nx : p.eval x ≠ 0 := h x hx
  have ny : p.eval y ≠ 0 := h y hy
  have aux {u v : ℝ} (hu : u ∈ Set.Ioo a b) (hv : v ∈ Set.Ioo a b)
      (hu' : p.eval u < 0) (hv' : 0 < p.eval v) : False := by
    obtain ⟨z,hz,he⟩ := isPreconnected_Ioo.intermediate_value hu hv p.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (p.eval u) (p.eval v) from ⟨hu'.le,hv'.le⟩)
    exact h z hz he
  rcases lt_or_gt_of_ne nx with h₁|h₁ <;> rcases lt_or_gt_of_ne ny with h₂|h₂
  · simp [signOf,h₁,h₂]
  · exact (aux hx hy h₁ h₂).elim
  · exact (aux hy hx h₂ h₁).elim
  · simp [signOf,h₁.not_gt,h₂.not_gt,nx,ny]

/-- Rolle sampling between adjacent roots. The hypothesis on H allows
identically zero inputs and nonzero constants without adding spurious roots. -/
theorem sample_signs {H : ℝ[X]} (hH : H ≠ 0) (p : Fin q → ℝ[X])
    (hp : ∀ i, p i = 0 ∨ p i ∣ H) (x : ℝ) :
    pattern p x = leftSigns p ∨ pattern p x = rightSigns p ∨
      ∃ y, (H * derivative H).IsRoot y ∧ pattern p x = pattern p y := by
  classical
  by_cases hx : H.IsRoot x
  · exact .inr (.inr ⟨x,by simp [IsRoot,eval_mul,show H.eval x = 0 from hx],rfl⟩)
  let S := H.roots.toFinset
  have mem (z : ℝ) : z ∈ S ↔ H.IsRoot z := by simp [S,mem_roots hH]
  let L := S.filter (· < x)
  let R := S.filter (x < ·)
  by_cases hl : L.Nonempty
  · right
    by_cases hr : R.Nonempty
    · right
      let a := L.max' hl
      let b := R.min' hr
      obtain ⟨ha,hax⟩ := Finset.mem_filter.mp (L.max'_mem hl)
      obtain ⟨hb,hxb⟩ := Finset.mem_filter.mp (R.min'_mem hr)
      have hax' : a < x := hax
      have hxb' : x < b := hxb
      have hfree (z : ℝ) (hz : z ∈ Set.Ioo a b) : ¬H.IsRoot z := by
        intro he
        rcases lt_trichotomy z x with h|h|h
        · exact hz.1.not_ge (L.le_max' _ (Finset.mem_filter.mpr ⟨(mem z).mpr he,h⟩))
        · exact hx (h ▸ he)
        · exact hz.2.not_ge (R.min'_le _ (Finset.mem_filter.mpr ⟨(mem z).mpr he,h⟩))
      have e : H.eval a = H.eval b := ((mem _).mp ha).trans ((mem _).mp hb).symm
      obtain ⟨y,hy,he⟩ := exists_deriv_eq_zero (hax'.trans hxb') H.continuousOn e
      rw [H.deriv] at he
      refine ⟨y,by simp [IsRoot,eval_mul,he],?_⟩
      funext i
      rcases hp i with hi|hi
      · simp [pattern,hi]
      exact same_sign ⟨hax',hxb'⟩ hy (p i) fun z hz h => hfree z hz (IsRoot.dvd h hi)
    · left
      funext i
      apply right_sign
      exact (hp i).imp_right fun hi y hy => lt_of_not_ge fun hle => hr
        ⟨y,Finset.mem_filter.mpr ⟨(mem y).mpr (IsRoot.dvd hy hi),lt_of_le_of_ne hle
          (fun e => hx (e.symm ▸ IsRoot.dvd hy hi))⟩⟩
  · left
    funext i
    apply left_sign
    exact (hp i).imp_right fun hi y hy => lt_of_not_ge fun hle => hl
      ⟨y,Finset.mem_filter.mpr ⟨(mem y).mpr (IsRoot.dvd hy hi),lt_of_le_of_ne hle
        (fun e => hx (e ▸ IsRoot.dvd hy hi))⟩⟩

/-- Sound and complete test once the moments at the distinct real roots of
H H' have been obtained. No squarefree or simple-root assumption on H. -/
theorem sign_decision {H : ℝ[X]} (hH : H ≠ 0) (hd : derivative H ≠ 0)
    (p : Fin q → ℝ[X]) (hp : ∀ i, p i = 0 ∨ p i ∣ H) (s : Vec q) (m : Vec q → ℤ)
    (hm : ∀ a, m a = ∑ x ∈ (H * derivative H).roots.toFinset, entry a (pattern p x)) :
    (∃ x, s = pattern p x) ↔ s = leftSigns p ∨ s = rightSigns p ∨ 0 < recover m s := by
  rw [realizes_iff _ _ _ hm]
  constructor
  · rintro ⟨x,rfl⟩
    exact (sample_signs hH p hp x).imp_right (Or.imp_right (fun ⟨y,hy,he⟩ =>
      ⟨y,Multiset.mem_toFinset.mpr ((mem_roots (mul_ne_zero hH hd)).mpr hy),he⟩))
  · intro hs
    have ht := H.roots.toFinset.finite_toSet
    obtain ⟨a,ha⟩ := ht.bddBelow
    obtain ⟨b,hb⟩ := ht.bddAbove
    rcases hs with h|h|⟨x,_,h⟩
    · refine ⟨a-1,h.trans (funext fun i => (left_sign ((hp i).imp_right fun hi y hy => ?_)).symm)⟩
      exact (sub_one_lt a).trans_le (ha (Multiset.mem_toFinset.mpr ((mem_roots hH).mpr (IsRoot.dvd hy hi))))
    · refine ⟨b+1,h.trans (funext fun i => (right_sign ((hp i).imp_right fun hi y hy => ?_)).symm)⟩
      exact (hb (Multiset.mem_toFinset.mpr ((mem_roots hH).mpr (IsRoot.dvd hy hi)))).trans_lt (lt_add_one b)
    · exact ⟨x,h⟩

end Row31.Hermite
end
