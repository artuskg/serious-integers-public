import row31_phasetests.Presentation
import row31_phasetests.Angles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Phase
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Real
open scoped ComplexConjugate

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {i j k : Fin s} {d : Datum}

/-- All tests here are finite tests on the presentation coefficients. -/
structure Trio (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (i j k : Fin s) : Prop where
  distinct : j ≠ i ∧ k ≠ i ∧ k ≠ j
  members : dominantIndices β = {i,j,k}
  degree : dominantDegree β Q = 1
  realBase : β i = (dominantModulus β : ℂ)
  pairBase : β k = conj (β j)
  pairPoly : Q k = (Q j).map (starRingEnd ℂ)
  positive : 0 < ((Q i).coeff 1).re
  linear : (Q j).natDegree = 1

/-- Recover the actual three indices. The counting and conjugation argument
specializes the v2 small_residual proof to the given degree and count. -/
lemma trio_of_residual (hp₀ : Presented d β Q)
    (hno : ¬IsOscillatingClass β Q) (hns : ¬IsStableClass β Q)
    (hd₀ : dominantDegree β Q = 1) (hcount : dominantCount β Q = 6) :
    ∃ i j k, Trio β Q i j k := by
  obtain ⟨n,H,a,u,r,hu,_,_,h,hs⟩ := hp₀
  have hp := base_positive hu h
  let l := skolemPeriod n
  classical
  let S := dominantIndices β
  let D := dominantDegree β Q
  obtain ⟨i,hi,hb,ha⟩ := fixed_of_no_osc h hs hno
  have hdi : (Q i).natDegree = D := by
    refine le_antisymm (Finset.le_sup (f := fun k => (Q k).natDegree) hi) (le_of_not_gt ?_)
    intro he
    rw [coeff_eq_zero_of_natDegree_lt he,Complex.zero_re] at ha
    exact (lt_irrefl _) ha
  have hex : ∃ j ∈ S, j ≠ i ∧ (Q j).natDegree = D := by
    by_contra! hneg
    exact hns (unique_top_stable hi hb ha fun j hj he =>
      lt_of_le_of_ne (Finset.le_sup (f := fun k => (Q k).natDegree) hj) (hneg j hj he))
  obtain ⟨j,hj,hji,hdj⟩ := hex
  let σ : ℂ →+* ℂ := starRingEnd ℂ
  have hs : Function.Injective σ := σ.injective
  have hd (z : ℂ) (hz : σ z = z) (p : ℂ[X]) :
      (p.map σ).eval z = σ (p.eval z) := by
    simpa only [hz] using p.eval_map_apply σ z
  have hc : IsClassForm u l r (fun i => σ (β i)) (fun i => (Q i).map σ) := by
    refine ⟨hs.comp h.1, fun i => (map_ne_zero_iff σ hs).mpr (h.2.1 i), ?_, ?_⟩
    · exact fun i => (Polynomial.map_ne_zero_iff hs).mpr (h.2.2.1 i)
    intro n
    have hh := congrArg σ (h.2.2.2 n)
    simp only [expPolySum, map_intCast, map_sum, map_mul, map_pow] at hh
    simpa only [expPolySum, hd (n : ℂ) (map_natCast σ n)] using hh
  obtain ⟨e,he⟩ := unique_form hc h
  have mem (a : Fin s) (hmem : a ∈ S) : e a ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [← (he a).1,show ‖σ (β a)‖ = ‖β a‖ from Complex.norm_conj _]
    exact (Finset.mem_filter.mp hmem).2
  have ei : e i = i := by
    apply h.1
    rw [← (he _).1,hb]
    exact Complex.conj_ofReal _
  have ne (a : Fin s) (hm : a ∈ S) (hn : a ≠ i) : e a ≠ a := by
    intro hh
    exact hn (h.1 ((hp a hm ((he a).1.trans (congrArg β hh))).trans hb.symm))
  have eji := e.injective.ne hji
  rw [ei] at eji
  have ejj := ne j hj hji
  have hde : (Q (e j)).natDegree = D := by
    rw [← (he j).2,natDegree_map_eq_of_injective hs,hdj]
  let U : Finset (Fin s) := {i,j,e j}
  have hU : U ⊆ S := by
    intro a ha'
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at ha'
    rcases ha' with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact mem _ hj
  let w := fun a => (Q a).natDegree + 1
  have hu : ∑ a ∈ U, w a = 3*(D+1) := by
    simp [U,w,hji.symm,eji.symm,ejj.symm,hdi,hdj,hde]
    omega

  have hD : D = 1 := hd₀
  have heq : S = U := by
    apply Finset.Subset.antisymm _ hU
    intro a ha'
    by_contra hn
    have h₀ := Finset.sum_sdiff hU (f := w)
    have hlt : 0 < ∑ b ∈ S \ U, w b := Finset.sum_pos
      (fun _ _ => Nat.succ_pos _) ⟨a,Finset.mem_sdiff.mpr ⟨ha',hn⟩⟩
    change ∑ a ∈ S, w a = 6 at hcount
    omega
  exact ⟨i,j,e j,⟨⟨hji,eji,ejj⟩,heq,hd₀,hb,(he j).1.symm,(he j).2.symm,
    hD ▸ ha,hdj.trans hD⟩⟩

def ratio (β : Fin s → ℂ) (j : Fin s) : ℂ := β j / (dominantModulus β : ℂ)

lemma Trio.unit (t : Trio β Q i j k) (hr : 0 < dominantModulus β) :
    ‖ratio β j‖ = 1 := by
  have hj : j ∈ dominantIndices β := by simp [t.members]
  rw [ratio,norm_div,(Finset.mem_filter.mp hj).2,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,div_self hr.ne']

lemma Trio.infinite (t : Trio β Q i j k) (h : Presented d β Q) :
    ¬IsOfFinOrder (ratio β j) := by
  obtain ⟨n,H,a,u,r,hu,_,_,hf,_⟩ := h
  intro ho
  obtain ⟨m,hm,he⟩ := ho.exists_pow_eq_one
  rw [ratio,← t.realBase,div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hf.2.1 i))] at he
  exact t.distinct.1 (power_injective hu hf hm he)

lemma Trio.sum (t : Trio β Q i j k) (hr : 0 < dominantModulus β)
    (c : Fin s → ℂ) (hc : c k = conj (c j)) (m : ℕ) :
    (∑ a ∈ dominantIndices β, c a * β a ^ m).re =
      dominantModulus β ^ m * ((c i).re + 2 * (c j * ratio β j ^ m).re) := by
  obtain ⟨hji,hki,hkj⟩ := t.distinct
  have hβ : β j ^ m = (ratio β j)^m * (dominantModulus β : ℂ)^m := by
    rw [← mul_pow,ratio,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  rw [t.members,Finset.sum_insert (by simp [hji.symm,hki.symm]),
    Finset.sum_insert (by simp [hkj.symm]),Finset.sum_singleton,t.realBase,t.pairBase,hc,
    ← map_pow, ← map_mul, Complex.add_re, Complex.add_re, Complex.conj_re, hβ,
    ← mul_assoc, ← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma Trio.lead (t : Trio β Q i j k) (hr : 0 < dominantModulus β) (m : ℕ) :
    dominantLead β Q m = dominantModulus β ^ m *
      (((Q i).coeff 1).re + 2 * ((Q j).coeff 1 * ratio β j ^ m).re) := by
  rw [dominantLead,t.degree]
  exact t.sum hr (fun a => (Q a).coeff 1) (by rw [t.pairPoly,coeff_map]) m

lemma Trio.part (t : Trio β Q i j k) (hr : 0 < dominantModulus β) (x : ℝ) (m : ℕ) :
    dominantPart β Q x m = dominantModulus β ^ m *
      (((Q i).coeff 1).re*x + ((Q i).coeff 0).re +
        2 * (((Q j).coeff 1 * x + (Q j).coeff 0) * ratio β j ^ m).re) := by
  have hx : (Q k).eval (x : ℂ) = conj ((Q j).eval (x : ℂ)) := by
    rw [t.pairPoly]
    simpa only [Complex.conj_ofReal] using (Q j).eval_map_apply (starRingEnd ℂ) (x : ℂ)
  have lin (a : Fin s) (ha : a ∈ dominantIndices β) :
      (Q a).eval (x : ℂ) = (Q a).coeff 1 * x + (Q a).coeff 0 := by
    have hd : (Q a).natDegree ≤ 1 := (Finset.le_sup (f := fun b => (Q b).natDegree) ha).trans_eq t.degree
    rw [eval_eq_sum_range' (show (Q a).natDegree < 2 by omega)]
    simp [Finset.sum_range_succ,add_comm]
  rw [dominantPart,t.sum hr (fun a => (Q a).eval (x : ℂ)) hx,
    lin i (by simp [t.members]),lin j (by simp [t.members])]
  simp [Complex.mul_re]

lemma Trio.balance (t : Trio β Q i j k) (h : Presented d β Q)
    (hno : ¬IsOscillatingClass β Q) (hns : ¬IsStableClass β Q) :
    ((Q i).coeff 1).re = 2 * ‖(Q j).coeff 1‖ := by
  have hr : 0 < dominantModulus β := by
    obtain ⟨_,_,_,_,_,_,_,_,hf,hs⟩ := h
    exact rho_pos hs hf.2.1
  have hu : (Q j).coeff 1 ≠ 0 := by
    rw [← t.linear,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr ((sampled h).2.2.2.1 j)
  have hl := lead_bound (t.unit hr) (t.infinite h) hu (A := ((Q i).coeff 1).re) (by
    intro m
    apply nonneg_of_mul_nonneg_right _ (pow_pos hr m)
    rw [← t.lead hr]
    exact le_of_not_gt fun hn => hno ⟨m,hn⟩)
  apply le_antisymm _ hl
  by_contra! hs
  let A := ((Q i).coeff 1).re
  let C₀ := ((Q i).coeff 0).re
  let u := (Q j).coeff 1
  let v := (Q j).coeff 0
  have hpos : 0 < A-2*‖u‖ := sub_pos.mpr hs
  apply hns
  refine ⟨max 0 ((2*‖v‖-C₀)/(A-2*‖u‖)),fun x hx m => ?_⟩
  obtain ⟨hx₀,hx₁⟩ := max_le_iff.mp hx
  rw [t.part hr]
  apply mul_nonneg (pow_nonneg hr.le _)
  have hn : -((u*x+v)*ratio β j^m).re ≤ ‖u‖*x + ‖v‖ := by
    apply (neg_le_abs _).trans
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, norm_pow, t.unit hr, one_pow, mul_one]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx₀])
  change 0 ≤ A*x+C₀+2*((u*x+v)*ratio β j^m).re
  linarith [(div_le_iff₀ hpos).mp hx₁]

/-- No angular variable, algebraic-number code or factorization occurs in this
predicate. The sign test on B uses the absolute value so the two conjugate
orientations give identical answers. -/
def Balanced (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (A B C E : ℝ) : Prop :=
  ∃ (i j k : Fin s) (ν : ℂ), Trio β Q i j k ∧ A = ((Q i).coeff 1).re ∧
    ‖ν‖ = 1 ∧ 2 * (Q j).coeff 1 = -(A : ℂ)*ν ∧
    B = |(2 * (Q j).coeff 0 * conj ν).im| ∧
    C = -(2 * (Q j).coeff 0 * conj ν).re ∧ E = ((Q i).coeff 0).re - C

theorem balanced_exists (h : Presented d β Q)
    (ho : ¬IsOscillatingClass β Q) (hs : ¬IsStableClass β Q)
    (hd : dominantDegree β Q = 1) (hc : dominantCount β Q = 6) :
    ∃ A B C E, Balanced β Q A B C E := by
  obtain ⟨i,j,k,t⟩ := trio_of_residual h ho hs hd hc
  let u := (Q j).coeff 1
  let A := ((Q i).coeff 1).re
  let ν : ℂ := -(2*u) / A
  have ha : 0 < A := t.positive
  have hb : A = 2 * ‖u‖ := t.balance h ho hs
  have hn : ‖ν‖ = 1 := by
    rw [show ν = -(2*u)/(A : ℂ) from rfl, norm_div,norm_neg,norm_mul,
      Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,← hb,div_self ha.ne']
  have he : 2*u = -(A : ℂ)*ν := by
    unfold ν
    have hn' := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp
  exact ⟨A,_,_,_,i,j,k,ν,t,rfl,hn,he,rfl,rfl,rfl⟩

theorem balanced_circle {A B C E : ℝ} (h : Presented d β Q) (hb : Balanced β Q A B C E) :
    0 < A ∧ 0 ≤ B ∧ ∃ ξ τ, Irrational ξ ∧ CircleFormula β Q A B C E ξ τ := by
  obtain ⟨i,j,k,ν,t,rfl,hν,he,rfl,rfl,rfl⟩ := hb
  have hr : 0 < dominantModulus β := by
    obtain ⟨_,_,_,_,_,_,_,_,hf,hs⟩ := h
    exact rho_pos hs hf.2.1
  obtain ⟨ξ,τ,hξ,ha⟩ := angles (t.unit hr) (t.infinite h) hν
  refine ⟨t.positive,abs_nonneg _,?_⟩
  by_cases hsign : 0 ≤ (2 * (Q j).coeff 0 * conj ν).im
  · refine ⟨ξ,τ,hξ,fun x m => ?_⟩
    rw [t.part hr,expand_circle hν he, (ha m).1,(ha m).2,abs_of_nonneg hsign]
    ring
  · refine ⟨-ξ,-τ,hξ.neg,fun x m => ?_⟩
    rw [t.part hr,expand_circle hν he, (ha m).1,(ha m).2,abs_of_neg (lt_of_not_ge hsign),
      show 2*π*(m*(-ξ)- -τ) = -(2*π*(m*ξ-τ)) by ring,Real.cos_neg,Real.sin_neg]
    ring

/-- The two excluded critical cases are uniformly stable at fixed real x,
which is stronger than nonnegativity on the diagonal x=m. -/
theorem circle_uniform {A B C E ξ τ : ℝ} (cf : CircleFormula β Q A B C E ξ τ)
    (ha : 0 < A) (he : 0 ≤ E) (caseE : 0 < E ∨ B = 0) : IsStableClass β Q := by
  let L := if E = 0 then 0 else B^2/(2*E)
  have hL : 0 ≤ L := by unfold L; split <;> positivity
  have hB : B^2 ≤ 2*E*L := by
    unfold L
    split_ifs with h
    · have h₀ := caseE.resolve_left (not_lt.mpr h.le)
      simp [h₀]
    · rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h)]
  refine ⟨(L-C)/A,fun x hx m => ?_⟩
  rw [cf]
  apply mul_nonneg (pow_nonneg (NNReal.coe_nonneg _) _)
  let y := A*x+C
  let t := 2*π*((m : ℝ)*ξ-τ)
  have hy : L ≤ y := by unfold y; linarith [(div_le_iff₀ ha).mp hx]
  have h0 := hL.trans hy
  have hb : B^2 ≤ 2*E*y := hB.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have ht := Real.sin_sq_add_cos_sq t
  have h1 := mul_nonneg h0 (sub_nonneg.mpr (Real.cos_le_one t))
  have hs : (B*Real.sin t)^2 ≤ (y*(1-Real.cos t)+E)^2 := by
    apply le_trans (b := 2*E*y * (Real.sin t)^2)
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    have hh : (Real.sin t)^2 ≤ 2*(1-Real.cos t) := by nlinarith [sq_nonneg (1-Real.cos t)]
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*E*y by positivity),
      sq_nonneg (y*(1-Real.cos t)-E)]
  change 0 ≤ y*(1-Real.cos t) - B*Real.sin t + E
  nlinarith [sq_le_sq₀ (abs_nonneg (B*Real.sin t)) (add_nonneg h1 he), sq_abs (B*Real.sin t),
    le_abs_self (B*Real.sin t)]

end Row31.Phase
end
